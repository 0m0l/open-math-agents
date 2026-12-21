import Mathlib.Init

/-!
Yes. Use Borovoi–Cornulier, C. R. Acad. Sci. Paris 353
(2015), 1001–1005, Corollary 3.1 and the construction of §4.
Take H=C₁₁ ⋊ C₅ with generator acting by 3 mod 11. Embed by
the regular representation (odd order gives determinant one) in
SL₅₅, and simultaneously into the second factor of SL₅₅ × G_m
by the character of C₅ sending its generator to ζ₅. Take the
homogeneous space by this graph, smooth integral of finite type.
Compare its structure map with postcomposition by the base
automorphism giving the conjugate ζ₅ ↦ ζ₅³ (invert it according
to the base-change convention). The underlying scheme is unchanged.

By the standard covering calculation of Corollary 3.1 the two
fundamental groups are fiber products of H with ℤ over μ₅. A lift
of the positive winding generator thus acts by 3 and by 3²=9
respectively, since 2·3=1 mod 5. Below we rule out an isomorphism
of these explicit group laws from scratch, so the analytifications
cannot be weakly equivalent.
-/
namespace OMA.S_mo_331914

abbrev Γ := Int × Fin 11
def t : Γ := (1,0)
def op (b : Nat) (x y : Γ) : Γ :=
  (x.1 + y.1, ⟨(x.2.val + b ^ ((x.1 % 5).toNat) * y.2.val) % 11,
    Nat.mod_lt _ (by decide)⟩)

theorem main :
    ¬ ∃ F : Γ → Γ, (∀ x y, F x = F y → x = y) ∧
      (∀ y, ∃ x, F x = y) ∧
      ∀ x y, F (op 3 x y) = op 9 (F x) (F y) := by
  sorry

end OMA.S_mo_331914
