# Four incidences on lightly marked rows in Lean 4

The [paper](paper.pdf) concerns a family F of four-element sets. Two rows touch when they share a triple. Let M be a maximum packing of pairwise non-touching rows. Mark a triple of U in M if some row outside M contains that triple and touches no other packed row. Each triple of a packed row is allowed at most four occurrences if that row has at most one mark, and at most three otherwise. The count includes the packed row itself. Triples belonging to no packed row are unrestricted.

## Main statements

After importing `AnclBridge`, the following declarations can be read with `#print` in namespace `Sauer.Anchors`.

- [AnclLiteral](formal/AnclLiteral.lean) gives `four_incidence_literal`. It counts marked triples and their multiplicities in F and gives a cover by at most 3|M| triples. [AnclFaces](formal/AnclFaces.lean) defines the literal test. [AnclFaceDegree](formal/AnclFaceDegree.lean) identifies marks with the points omitted from their rows, proving that the literal and internal formulations agree.
- [AnclConclusion](formal/AnclConclusion.lean) proves `mixed_three`, providing three covers of total size at most 9|M|. The resulting single-cover bound is `mixed_bound`.
- `erdos_719_component_test` proves the decomposition bound in rank three if the test holds separately in each component of the simplex family, connected by paths of shared triples as defined in [AnclPaths](formal/AnclPaths.lean). A maximum packing may be chosen separately for each component.
- [AnclHigher](formal/AnclHigher.lean) gives `erdos_719_incidence_tree` for a recursive reduction through links. Its `LinkTree` specifies the condition, including the residual family at each step. The same file provides a lemma for a specific choice of packing and cover.
- [AnclBridge](formal/AnclBridge.lean) states `erdos_719_restricted` with the quantifiers and conclusion from Formal Conjectures, inserting `LinkTree r (simplices H r)` as an explicit additional hypothesis. The [comparison script](ci/upstream.py) checks five definitions, the quantifiers, the exact location of this condition and the conclusion against the pinned source. The theorem applies when that condition is supplied. The general problem and the case allowing four occurrences at every packed row are outside the result.

## The proof of the mixed bound

The [audit list](formal/Audit.lean) gives the names of the intermediate results. In `Sauer.FourUse`, [MulPattern](formal/MulPattern.lean) shows that the auxiliary edge in a minimizing complete component forces a repeated sender. The [ordinary](formal/AnclThird.lean) and [auxiliary](formal/AnclTwice.lean) cases then restrict the contacts of the relevant rows. These arguments use minimality and changes of the chosen contacts.

The formal proof includes the geometric restrictions, exchanges, choices of colours and total cost. Some intermediate arguments differ from the presentation in the article. For example, [AnclBalance](formal/AnclBalance.lean) obtains two representatives with distinct colours by using Hall's condition. The [closing argument](formal/AnclClosing.lean) combines the choices. [AnclExtended](formal/AnclExtended.lean) derives the three-cover bound under an intermediate condition which is discharged in [AnclConclusion](formal/AnclConclusion.lean).

The [C++ and Python tests](checks/README.md) check local configurations and examples separately. Their output is not an assumption of the formal proof.

## Reproduce from a clean checkout

Use Lean and Mathlib v4.33.1 on a system with Git, curl, Python 3 and the Lean toolchain. The workflow installs Lean on Ubuntu using the pinned helper in `ci`. The C++20 and Python checks have a separate job. On macOS, if the system compiler cannot find the C++ standard headers, point it to the active SDK before running `checks/verify.py`.

```bash
export CXX="clang++ -isysroot $(xcrun --show-sdk-path) -isystem $(xcrun --show-sdk-path)/usr/include/c++/v1"
```

Run the following checks from the repository root.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/upstream.py --upstream
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative-lean.py
```

The dependency fetch is for a clean directory. It checks out the precise revisions in the manifest. The release includes 252 local Lean files counting the audit module. The axiom check reads 747 reports for the new modules and permits only `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay is a separate step. The negative controls first recompile thirteen unchanged uses of the theorems, then change one premise or conclusion per example. A proof error is required in each changed example. Those tests measure sensitivity of these proofs to the edits. They do not decide whether the altered claims are true.
