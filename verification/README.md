# Verification receipts

* `comparator-20261128-section5b/`: the Linux Comparator run that certifies the 59 statements of the paper's version: the build and
  comparison log (`linux-run.log`, with three `Your solution is okay!`, one per suite), the SHA-256 hashes of the source
  files before the run (`sources.sha256`) and the check that the local sources were unchanged afterwards.
* `CERTIFICATES.md`: all Comparator runs of the project.
* `formal_dag.pdf`: the dependency DAG of the formal proofs (Figure 4 of the paper). `formal_dag.lean` reads the edges
  off the proof terms (`lake env lean formal_dag.lean` inside a build of the formalisation; output
  `formal_dag_edges.txt`), and `formal_dag_tikz.py` draws them and checks that the drawn arrows are exactly their
  transitive reduction.
