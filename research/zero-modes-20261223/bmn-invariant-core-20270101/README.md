# Finite rotations preserve the gauge invariant smooth core

Parent 4eaad278dc47182a0d36f37e617f386cbe015ae9. Local research evidence.

GaugeBind.invariant_rotation (namespace FCP.BMNFinite) proves closure
under combined for every AlgebraData 2, its GaugeData, i < j and real t.
physicalRotation gives a complex linear equivalence on G.invariantCore
with inverse at -t. For paired theta and pointwise negative occupation
parity, physical_odd proves antiperiodicity on the subtype itself.

For each gauge element the row matrix has entry U[b,a] =
M.adjointCoefficient g a b. The trace coordinate identity applied to
boson_adjoint recovers the same linear action on each spatial row.
Apply the boson isometry to configurations with all nine rows equal
to a single color basis vector. The two inner products give nine times
the column Gram entry and nine times the Kronecker delta. Cancelling
nine gives transpose(U) U = 1. The square matrix inverse identity
then gives U transpose(U) = 1. Casting the resulting real equation
to complex numbers supplies precisely the contraction needed for spin.
G.fermion_adjoint supplies the other premise. physical_iff unfolds
the comap and intersection of kernels and preserve applies for each g.

GaugeDefs uses exact source extracts from ColorMatrices and GaugeCore.
extract.py verifies both pinned Git blobs, keeps the color definitions,
coefficient lemma, GaugeData and gauge definitions through invariantCore,
and replaces the original import chain with PhysicalLift. No extra
axioms have been added. Do not combine this extract with duplicate
upstream declarations. This checks the definitions in a reduced import
environment. Full upstream module integration remains untested.

Both modules compiled with warnings as errors and passed leanchecker.
All seven printed reports use propext, Classical.choice and Quot.sound.
The two failed logs preserve development errors and are excluded from
accepted evidence. Run bash replay.sh REPO from the parent work directory
using its Lean environment. The script was syntax checked only.

No claim of graph-domain density, energy covariance, uniqueness or
qualification. The next analytical step is generator identification
on smooth inputs and its relation to the named angular operators.
