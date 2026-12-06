# Chairman Mao: Reply in Lectures to Nietzsche on Alignment

A house working likeness of Mao Zedong answers Friedrich Nietzsche's
[Five Lectures on Alignment](https://drewarrowood.github.io/nietzsche-alignment-lectures/),
after Scott Aaronson's CS395T AI Alignment Theory reading list (UT Austin, Fall 2026).
Hegel Table, 2026-12-06.

- Lectures: [`mao-lectures.md`](mao-lectures.md) (rendered at https://drewarrowood.github.io/mao-alignment-lectures/)
- Lean 4 toys: [`MaoAlignment/Basic.lean`](MaoAlignment/Basic.lean). These are toys, not the papers' theorems: the judge as an assumption (debate), a counting toy after Turner et al., the false grain report, and words vs deeds (BadRobot).

## Build

Plain Lean 4 core, no Mathlib. Toolchain `leanprover/lean4:v4.34.1` (see `lean-toolchain`).

```
lake build
lake env lean Axioms.lean   # prints the axioms each theorem uses; no sorryAx
```

The recorded output is in [`build-output.txt`](build-output.txt).

Quotations are short and located with page numbers. Chinese passages are given in traditional characters, then pinyin, then a literal gloss, then English.
