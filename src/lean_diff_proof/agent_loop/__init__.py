"""
A closed loop between an AI agent (an OpenAI-compatible chat endpoint) and the verified Python checker.

The agent gets a function and an instruction (optimize, refactor, simplify, fix a seeded bug, rewrite
without branches or without the loop, optimize with a hint about wide inputs, or make a requested
change), and returns a new version. The checker (`frontends/python_check.py`, kind `python` of
`diffprove-check`) compares it with the contract, the original function, on every typed input: for
equivalence, or, for a requested change, against a hidden oracle intent. A counterexample is replayed in
CPython, then given back to the agent, for a bounded number of rounds.

- `tasks`: function cases, from a pluggable task source, and the tasks built on them;
- `corpus`: the task sources of real functions (TheAlgorithms/Python, the standard library) and of
  authored loops;
- `evolve`: the change requests and their oracle intents;
- `agent`: the configuration and the chat client (stdlib only);
- `loop`: one checked round and the loop over the rounds, logged as JSONL;
- `report`: the summary of a results directory.

See `docs/agent-loop.md`.
"""
