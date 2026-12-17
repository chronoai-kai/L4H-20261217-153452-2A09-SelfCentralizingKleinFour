# Klein four centralizers in Henriksson’s embedding

The embedding in Adam Henriksson’s Proposition 3.1 does not preserve
self-centralization of a Klein four subgroup. The obstruction is the
nontrivial elementary abelian 2-group in the kernel of the projection
from the new group to the wreath product.

Let $H=\langle a,b\rangle\cong C_2^2$ act on a nonzero elementary
abelian 2-group $M$. Given $x\ne0$, either $x$ is fixed by $a$ or
$a(x)+x$ is a nonzero vector fixed by $a$. Call the resulting vector
$y$. Either $y$ is also fixed by $b$, or $b(y)+y$ is nonzero and fixed
by both $a$ and $b$. The commutation of the two automorphisms ensures
that the latter vector is fixed by $a$. Lean 4.35.0 verifies this
argument in CommonFixed.lean, with only propext, Classical.choice, and
Quot.sound in the axiom audit.

In Henriksson’s notation, $M=\ker\rho$ is nontrivial and normal in $E$
when $A$ is nontrivial. The embedding $j$ has $j(A)\cap M=1$. If
$H\le A$ is a Klein four group, conjugation by $j(H)$ acts on $M$.
The preceding argument gives a nonidentity element of $M$ centralizing
$j(H)$ and lying outside $j(H)$. Taking even one embedding step
therefore loses the defining centralizer equality.

Run python3 replay.py in this directory. It evaluates both products in
the finite model $A=H=C_2^2$, with $S=C_3$ as a test input for the
embedding formulas. The extra element has the identity projection
and takes the value $\sum_{h\in H}[h]$ at the two points
$(0,0,0,0)$ and $(1,1,1,1)$ of $O=C_3^4$. Both points and the value
are fixed under $H$, and the two values sum to zero. The replay
checked commutation with all four embedded elements by multiplying
each pair in both orders.

Henriksson’s separate construction for Problem 20.95 explicitly
excludes subgroups of order four. The locally finite conclusion in
Problem 15.100 remains open in the work checked here.

The Lean proof, replay, and source comparison were developed in Codex
using GPT-6 and are shared under CC BY 4.0.

[Henriksson, Proposition 3.1](https://doi.org/10.5281/zenodo.24913807) · [Henriksson, Theorem A](https://doi.org/10.5281/zenodo.24906923) · [Problem 15.100 and earlier reductions](https://github.com/lean4human/L4H-20261217-153452-2A09-SelfCentralizingKleinFour/issues/2)
