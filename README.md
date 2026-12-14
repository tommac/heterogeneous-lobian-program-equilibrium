# Heterogeneous Provability Reflexivity: Wedge-Gluing Impossibility, the 1-Consistency Band, and Threshold Program Equilibrium

**Tom Maciejewski** · Preprint, 2026 · [Read the paper (PDF)](paper.pdf) · [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25213786.svg)](https://doi.org/10.5281/zenodo.25213786)

## Abstract

In one-shot program equilibrium, players submit programs that read each other's source code before acting. In Godel–Lob logic ($\mathrm{GL}$), two `FairBot` programs cooperate in the Prisoner's Dilemma via Lob's theorem, while two `PrudentBot` programs ($T + \mathrm{Con}(T)$) cooperate with each other and `FairBot` yet defect against `CooperateBot`. Prior analyses assume a shared theory $T$. Here we study heterogeneous reasoners with distinct $\Sigma_1$-sound extensions $T_1, \dots, T_N \supseteq I\Sigma_1$ in polymodal logic $\mathrm{GL}_N^{\Sigma_1}$ (individual $\mathrm{GL}$ plus $\Box_j \varphi \to \Box_i \Box_j \varphi$, with no cross-consistency axioms). First, $R_i \circ R_j \subseteq R_j$ and irreflexivity force transitivity and strict acyclicity of $\bigcup_{i=1}^N R_i$, extending Sambin–De Jongh fixed-point uniqueness to $N$ reasoners (sharp on $2$ worlds without $\Box_j \varphi \to \Box_i \Box_j \varphi$). Second, in $N$-player $k$-threshold public-goods dilemmas, heterogeneous `ThresholdFairBot` coalitions of size $s \ge k$ cooperate universally without mutual consistency proofs, whereas for $s < k$ every consistent member defects in one step, giving strict Nash equilibrium at $s = k$. Third, a Wedge-Gluing Impossibility Theorem proves that no positive ($\Sigma_1$-halting) modal strategies $(M_1(\Box_1), M_2(\Box_2))$ can both defect against `CooperateBot` at a consistent world and guarantee cooperation across consistent $\mathrm{GL}_2^{\Sigma_1}$ models. Fourth, heterogeneous `PrudentBot` cooperates only when $T_1 + \mathrm{Con}(T_1) \vdash \mathrm{Con}(T_2)$ and $T_2 + \mathrm{Con}(T_2) \vdash \mathrm{Con}(T_1)$ (failing even for $\mathrm{PA}$ vs. $\mathrm{PA} + \mathrm{Con}(\mathrm{PA})$ or $\mathrm{ZFC}$), while Rosser predicates satisfy $\vdash \neg \Box^{\mathrm{R}}\bot$ yet violate Lob's rule. All 24 theorems and two conjectures are checked in Lean 4.35.0.

## What was done

- Joint Acyclicity and Polymodal Sambin-De Jongh Uniqueness (Theorem 2): proves in GL_N^{Sigma_1} (individual GL plus bidirectional Cross-Sigma_1-Completeness Box_j phi -> Box_i Box_j phi) that R_i o R_j <= R_j collapses every alternating accessibility path to a single step in its final modality, forcing strict acyclicity of U_i R_i and unique simultaneous modalized fixed points (sharp on 2 worlds without Cross-Sigma_1-Completeness).
- Heterogeneous k-of-N Threshold Program Equilibrium (Theorem 3): proves that heterogeneous ThresholdFairBot coalitions of size s >= k cooperate universally across distinct theories without mutual consistency proofs, defect in one step at consistent worlds for s < k, and form a strict Nash program equilibrium at s = k.
- Constructive Disjoint-Cone Wedge-Gluing Impossibility and 1-Consistency Band (Theorems 5-6): proves constructively (without Classical.choice) that no pair of positive Sigma_1 modal strategies can both defect against CooperateBot at a consistent root and guarantee cooperation across consistent GL_2^{Sigma_1} models; characterizes heterogeneous PrudentBot cooperation via T_1 + Con(T_1) |- Con(T_2) and T_2 + Con(T_2) |- Con(T_1) plus Rosser-Kreisel Lob duality.
- Zero-dependency Lean 4.35.0 formalization (`anc/lean/`, package `HeteroLobEquilibrium`, 24 audited theorems covering every theorem in the paper, core `Init` only, zero custom axioms) with `#print axioms` audit (`AxiomAudit-output.txt`) and standalone stdlib Python 3 verifier (`anc/verify.py`).

## Contents

| File | What it is |
|---|---|
| [`paper.pdf`](paper.pdf) | The paper (9 pages) |
| [`paper.tex`](paper.tex) | Its LaTeX source |
| [`anc/lean/`](anc/lean/) | Zero-dependency Lean 4.35.0 formalization (`HeteroLobEquilibrium`, 24 audited theorems) and `#print axioms` audit (`AxiomAudit.lean`, `AxiomAudit-output.txt`). |
| [`anc/verify.py`](anc/verify.py) | Standalone Python 3 verification suite (standard library only; RuntimeError guards; <1 second) exhaustively verifying polymodal GL_2^{Sigma_1} frame acyclicity, fixed-point uniqueness, k-of-N threshold equilibrium, wedge-gluing countermodels, and 1-consistency band conditions. |
| [`anc/verification-output.txt`](anc/verification-output.txt) | What the scripts printed when this version was built |

## Checking the computations

```bash
python3 anc/verify.py
```

## Citing this paper

```bibtex
@misc{maciejewski2026heterolob,
  author = {Maciejewski, Tom},
  title  = {Heterogeneous {Provability} {Reflexivity}: {Wedge-Gluing} {Impossibility}, the 1-Consistency {Band}, and {Threshold} {Program} {Equilibrium}},
  year   = {2026},
  note   = {Preprint},
  doi    = {10.5281/zenodo.25213786},
}
```

## Status

This is a preprint and has not been peer reviewed. If you find an error, please open an issue.

## License

The paper is licensed under [CC BY 4.0](LICENSE). The code in `anc/` is under the [MIT License](LICENSE-CODE).
