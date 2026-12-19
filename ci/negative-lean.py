"""Check thirteen signatures and thirteen targeted changes with Lean."""
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

ci = Path(__file__).resolve().parent
formal = ci.parent / "formal"
positive = (ci / "positive.lean.in").read_text()
negative = (ci / "negative.lean.in").read_text()
edits = [
    ("ordinary edge", "    (contacts M T).card ≤ 2 :=\n  ordinary_exact a b g z i j e", "    (contacts M T).card ≤ 1 :=\n  ordinary_exact a b g z i j e"),
    ("repeated sender", "    (contacts M T).card ≤ 2 :=\n  auxiliary_exact a b g z i v t x", "    (contacts M T).card ≤ 1 :=\n  auxiliary_exact a b g z i v t x"),
    ("three colours", "    ∃ c : β → Fin 3, ∀ i ∈ P, ∃ a ∈ V, ∃ b ∈ V,\n      0 < wt i a ∧ 0 < wt i b ∧ c a ≠ c b :=", "    ∃ c : β → Fin 2, ∀ i ∈ P, ∃ a ∈ V, ∃ b ∈ V,\n      0 < wt i a ∧ 0 < wt i b ∧ c a ≠ c b :="),
    ("distinct targets", "    (l : S.Nonempty → S' ≠ S) (k : N.Nonempty → R ≠ N) : U ≠ W :=\n  Held.distinct x y m sz z l k", "    (l : S.Nonempty → S' ≠ S) (k : N.Nonempty → R ≠ N) : U = W :=\n  Held.distinct x y m sz z l k"),
    ("incompatible releases", "    (sz : Uniform 4 F) (z : Apart X' Y) (g : Apart X Y) : False :=\n  MayRelease.unique x j sz z g", "    (sz : Uniform 4 F) (z : Apart X' Y) (g : Apart X Y) : True :=\n  MayRelease.unique x j sz z g"),
    ("three marks", "    2 ≤ (ready (marks M F U) (veto M F s O buy U)).card :=\n  Register.three r g m sz b i h", "    3 ≤ (ready (marks M F U) (veto M F s O buy U)).card :=\n  Register.three r g m sz b i h"),
    ("four marks", "    ready (marks M F U) (veto M F s O buy U) = univ :=\n  Register.four r i h", "    ready (marks M F U) (veto M F s O buy U) = ∅ :=\n  Register.four r i h"),
    ("total cost", "      (∑ c, (C c).card) ≤ 9 * M.card :=\n  three_of_repeats a h", "      (∑ c, (C c).card) ≤ 8 * M.card :=\n  three_of_repeats a h"),
    ("parts", "      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 :=\n  ByParts.from_repeats n H k h r", "      D.card < Hypergraph.cliqueExtremalNumber n 3 4 :=\n  ByParts.from_repeats n H k h r"),
    ("repetition", "    Repeated M F w U p ∨ Repeated M F w U q :=\n  g.pattern z b a i j e", "    Repeated M F w U p ∧ Repeated M F w U q :=\n  g.pattern z b a i j e"),
    ("literal cover", "      (∀ U ∈ F, ∃ T ∈ C, T ⊆ U) ∧ C.card ≤ 3 * M.card :=\n  four_incidence_literal s m b", "      (∀ U ∈ F, ∃ T ∈ C, T ⊆ U) ∧ C.card ≤ 2 * M.card :=\n  four_incidence_literal s m b"),
    ("connected components", "      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 :=\n  erdos_719_component_test n H p h", "      D.card < Hypergraph.cliqueExtremalNumber n 3 4 :=\n  erdos_719_component_test n H p h"),
    ("higher ranks", "          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=\n  erdos_719_restricted", "          D.card < Hypergraph.cliqueExtremalNumber n r (r + 1) :=\n  erdos_719_restricted"),
]
want = positive
for label, a, b in edits:
    if want.count(a) != 1:
        raise ValueError(f"Signature changed for {label}.")
    want = want.replace(a, b)
if want != negative:
    raise ValueError("Unexpected edit in negative tests.")

with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Signature.lean"
    for txt, changed in [(positive, False), (negative, True)]:
        file.write_text(txt)
        args = ["lake", "env", "lean", "-j1", "-DwarningAsError=true",
                str(file.relative_to(formal))]
        test = sp.run(args, cwd=formal, text=True, capture_output=True)
        log = test.stdout + test.stderr
        if not changed:
            if test.returncode != 0 or log.strip():
                raise RuntimeError(log)
            print("Accepted thirteen unchanged signatures.", flush=True)
            continue
        if test.returncode != 1 or any(term in log.lower() for term in
                ["unknown module", "unknown identifier", "unexpected token",
                 "unexpected end", "invalid field", "maximum recursion",
                 "maximum number of heartbeats", "out of memory"]):
            raise RuntimeError(log)
        errors = re.findall(r"Signature.lean:(\d+):\d+: error: (.*)", log)
        if [int(n) for n, _ in errors] != [14,21,30,36,41,47,52,59,68,74,82,88,97]:
            raise RuntimeError(log)
        for (line, reason), (label, _, _) in zip(errors, edits):
            if "type mismatch" not in reason.lower():
                raise RuntimeError(log)
            print(f"Rejected edit to {label} at line {line}. {reason}", flush=True)
