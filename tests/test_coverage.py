"""The coverage table is generated from the frontends, and the page of the docs is that table."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from lean_diff_proof import cli, coverage
from lean_diff_proof.frontends import nginx

ROOT = Path(__file__).resolve().parent.parent


class TestCoverage(unittest.TestCase):
    def test_page_is_up_to_date(self) -> None:
        page = (ROOT / "docs" / "coverage.md").read_text(encoding="utf-8")
        self.assertEqual(page, coverage.render(), "regenerate it: lean-diff-proof coverage > docs/coverage.md")

    def test_command_prints_the_page(self) -> None:
        import contextlib
        import io

        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(cli.main(["coverage"]), 0)
        self.assertEqual(out.getvalue(), coverage.render())

    def test_statuses_are_known(self) -> None:
        for name, entry in nginx.directive_coverage().items():
            with self.subTest(name=name):
                self.assertIn(entry.status, coverage.STATUS_TEXT)

    def test_every_modeled_directive_of_a_location_is_listed(self) -> None:
        listed = nginx.covered_directives()
        for name in nginx._LOCATION_DIRECTIVES | nginx._PASS_DIRECTIVES | nginx._LOCAL_CONTROL:
            with self.subTest(name=name):
                self.assertIn(name, listed)

    def test_ignored_directives_keep_a_location_modeled(self) -> None:
        places = {   # where each family may appear
            "listen, logs, gzip, SSL, buffers, timeouts": "http {{ server {{ listen 80; location /a {{ proxy_pass http://u; {} 1; }} }} }}",
            "upstream, map, geo, log_format": "http {{ {} 1; server {{ listen 80; location /a {{ proxy_pass http://u; }} }} }}",
            "events, worker_processes, user": "{} 1; http {{ server {{ listen 80; location /a {{ proxy_pass http://u; }} }} }}",
        }
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory, "a.conf")
            for family, (names, _) in nginx._IGNORED_COVERAGE.items():
                self.assertGreater(len(names), 5)
                for name in sorted(names - {"events", "stream", "mail"}):     # these three open blocks
                    with self.subTest(name=name):
                        path.write_text(places[family].format(name))
                        routes = [route for server in nginx.parse_nginx_conf(path).servers for route in server.routes]
                        self.assertTrue(routes)
                        self.assertFalse(any(route.opaque for route in routes))

    def test_opaque_directives_make_a_location_opaque(self) -> None:
        names = sorted(name for name, status in nginx.covered_directives().items() if status == "opaque")
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory, "a.conf")
            for name in names:
                with self.subTest(name=name):
                    path.write_text(f"http {{ server {{ listen 80; location /a {{ {name} x; }} }} }}")
                    routes = [route for server in nginx.parse_nginx_conf(path).servers for route in server.routes]
                    self.assertTrue(any(route.opaque for route in routes))


if __name__ == "__main__":
    unittest.main()
