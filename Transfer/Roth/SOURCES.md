The files in this directory except Signs.lean adapt Samuel Schlesinger's
Apache 2.0 proof and supporting lemmas from
[CSLib Frontier](https://github.com/cslib-community/cslib-frontier/tree/f94cbdcf742ad773666384ac98f30f0ee19763e7/CslibFrontier).
Christian Reitwiessner coauthored FiniteAbelian.lean. See LICENSE.

The proof is compiled from source against Mathlib 4.35.0.
Imports now point at the local files or Mathlib, and unused parts of
the logarithm and Hölder modules have been dropped. Signs.lean replaces
the Boolean hypercontractivity dependency with a direct moment argument.
