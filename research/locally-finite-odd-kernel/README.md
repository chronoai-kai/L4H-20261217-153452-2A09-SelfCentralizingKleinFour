# Descent through locally finite odd kernels

Suppose a periodic group has a self-centralizing Klein four subgroup. If the kernel of a quotient map is locally finite and all its elements have odd order, the image is again a self-centralizing Klein four subgroup. Local finiteness of the quotient also implies local finiteness of the original group.

To check the centralizer, take a lift of an element centralizing the image. The two Klein four subgroups before and after conjugation by that lift generate a finitely generated subgroup with image of order four. Its kernel is locally finite and has finite index, so Schreier's lemma makes the kernel finitely generated and hence finite. The kernel has odd order by Cauchy's theorem. The two Klein four subgroups are therefore Sylow two-subgroups of this finite group. Conjugacy inside it lets us adjust the lift and apply the original centralizer equality.

For example, in the product of the symmetric group on three letters with a cyclic group of order two, take a transposition together with the second factor as the Klein four subgroup. The kernel consisting of the three-cycles and the identity in the first factor has order three. A three-cycle moves the chosen transposition, while its quotient image centralizes the image of the Klein four subgroup. The conjugating adjustment is needed in this case.

This extends the finite odd-order quotient argument in the discussion. The general periodic-group question remains open. [Finite-kernel argument](https://github.com/lean4human/L4H-20261217-153452-2A09-SelfCentralizingKleinFour/issues/2#issuecomment-7830363185) · [Frozen statement](https://github.com/lean4human/L4H-20261217-153452-2A09-SelfCentralizingKleinFour/blob/eeaf07014e9e0871fd930a7711ed26ae7861dc57/lean/targets/proposition/Target.lean)

With the pinned environment built, run from the repository root.

~~~sh
topic_root="$PWD"
proof_dir="$topic_root/research/locally-finite-odd-kernel"
cd "$topic_root/lean/environment"
lake env sh -c 'export LEAN_PATH="$2:$LEAN_PATH"
  lean --trust=0 --root="$1" -o "$2/Target.olean" "$1/lean/targets/proposition/Target.lean" &&
  lean --trust=0 -DwarningAsError=true --root="$2" "$2/OddKernelDescent.lean"' sh "$topic_root" "$proof_dir"
~~~

Lean 4.35.0 reported propext, Classical.choice and Quot.sound for the audited declarations. The original Lean code and explanation are licensed under CC BY 4.0.

## Abelian normal subgroups in the reduced case

Lean combines the absence of nontrivial finite normal subgroups and the absence of nontrivial locally finite normal subgroups of odd element orders. Under both reductions, a periodic group with the marked self-centralizing Klein four has no nontrivial abelian normal subgroup. In an abelian normal subgroup, the elements whose square is one form a finite normal subgroup of the ambient group. If it is trivial, periodicity forces all element orders in the abelian subgroup to be odd. A finitely generated abelian torsion group is finite, so the entire abelian subgroup is locally finite and the odd-order reduction applies. The general question remains open. [Two-torsion proof by auricautolive-cell](https://github.com/lean4human/L4H-20261217-153452-2A09-SelfCentralizingKleinFour/issues/2#issuecomment-7855595520)

After checking the frozen target, build `ElementaryTwoTorsion`, `TwoTorsion` and `AbelianNormalReduction` with Lean 4.35.0, pinned Mathlib, trust level zero and warnings treated as errors. Both reused files are available under CC BY 4.0 and include attribution.

## Actions with trivial common fixed subgroup

Lean verifies a conditional counterexample. Suppose a Klein four group acts by automorphisms on an infinite finitely generated periodic group, and the identity is the only element fixed by the whole Klein four. The complement in the semidirect product is self-centralizing because any element centralizing it must have a fixed first coordinate. The semidirect product is periodic because a positive power of any element lies in the periodic normal subgroup. The normal subgroup is infinite and finitely generated, so local finiteness fails. The existence of such an action remains open here. [Written reduction and its action case](https://github.com/lean4human/L4H-20261217-153452-2A09-SelfCentralizingKleinFour/issues/2#issuecomment-7875837267)

Run the replay above with `FixedPointFreeAction.lean` in place of `OddKernelDescent.lean`. The theorem `KleinFourReduction.periodic_fixed_point_free_action_suffices` uses propositional extensionality, classical choice and quotient soundness.

## Three fixed factors in the odd-order branch

Lean verifies existence and uniqueness of the ordered product of elements fixed by the three nonidentity members of the Klein four action. Let the commuting involutions be $\alpha$ and $\gamma$, and set $\beta=\alpha\gamma$. The common fixed subgroup is trivial, and every element of the acted-on group has finite odd order. The proof verifies unique square roots and unique solutions to $t x^{-1} t=y$, then constructs the three factors using the square-root formulas in the written reduction. Lean also checks that a fixed subgroup on which a commuting involution acts with only the identity fixed is abelian. [Prior three-factor argument and formula](https://github.com/lean4human/L4H-20261217-153452-2A09-SelfCentralizingKleinFour/issues/2#issuecomment-7926863527)

For a finite nonabelian check, take the order-27 group of triples over the field of three elements with multiplication $(x,y,z)(u,v,w)=(x+u,y+v,z+w+xv)$. Let $\alpha$ act by signs $(-,+,-)$ and $\gamma$ by $(+,-,-)$. Their common fixed subgroup consists of the identity. Exact enumeration verifies all 27 factorizations and agrees with the square-root formulas. For instance $(1,2,1)$ factors as $(0,2,0)(0,0,1)(1,0,0)$ in the stated order.

With the same Lean 4.35.0 and Mathlib environment, copy `OddSquareRoots.lean` and `OddFactors.lean` to a scratch directory. Run these commands there with the scratch directory and built dependencies on `LEAN_PATH`.

```sh
lean --trust=0 -DwarningAsError=true -o OddSquareRoots.olean OddSquareRoots.lean
lean --trust=0 -DwarningAsError=true OddFactors.lean
```

The axiom audits list `propext`, `Classical.choice` and `Quot.sound`. The quotient structure and the existence of an infinite example remain open here.
