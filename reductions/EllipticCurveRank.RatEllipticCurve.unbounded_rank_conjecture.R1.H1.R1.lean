import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1
import Mathlib

/-!
# Bounding families of rational points distinct modulo doubling

In a finitely generated abelian group, record the parity of the free
coordinates and the residual torsion class modulo doubles. The second
factor has exactly as many classes as the kernel of doubling on torsion.
This keeps the loss to a factor of four on elliptic curves, independently
of any odd torsion. The construction problem asks for actual rational
points, so a large group of locally soluble classes alone does not suffice.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1_H1_R1

/-- Finite generation of the group of rational points. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Among five points killed by doubling two must coincide. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (P : Fin 5 → E.Point),
    (∀ i, P i + P i = 0) → ¬ Function.Injective P

/-- Arbitrarily large finite families with no difference of distinct
members equal to twice a rational point on the same curve. -/
def H3 : Prop :=
  ∀ m : ℕ, ∃ (E : WeierstrassCurve.Affine ℚ) (_ : E.IsElliptic) (P : Fin m → E.Point),
    ∀ i j : Fin m, ∀ Q : E.Point, P i - P j = Q + Q → i = j

lemma torsion_finite (G : Type) [AddCommGroup G] [Module.Finite ℤ G] :
    Finite (Submodule.torsion ℤ G) := by
  have : AddGroup.FG (Submodule.torsion ℤ G) := Module.Finite.iff_addGroup_fg.mp inferInstance
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro x
  have hx : x.val ∈ (Submodule.torsion ℤ G).toAddSubgroup := x.property
  rw [Submodule.torsion_int, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hx
  obtain ⟨n, hn, he⟩ := hx
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext he⟩

lemma double_index (T : Type) [AddCommGroup T] [Finite T] (d : T →+ T) :
    Nat.card (T ⧸ d.range) = Nat.card d.ker := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card d.range from Nat.card_pos)
  rw [← AddSubgroup.index_eq_card, AddSubgroup.index_mul_card, mul_comm,
    ← AddSubgroup.index_ker, AddSubgroup.index_mul_card]

lemma packing_bound {G : Type} [AddCommGroup G] [Module.Finite ℤ G]
    (small : ∀ P : Fin 5 → G, (∀ i, P i + P i = 0) → ¬ Function.Injective P)
    {m : ℕ} (P : Fin m → G) (sep : ∀ i j : Fin m, ∀ Q : G, P i - P j = Q + Q → i = j) :
    m ≤ 2 ^ Module.finrank ℤ G * 4 := by
  classical
  let T := Submodule.torsion ℤ G
  have : Finite T := torsion_finite G
  let d : T →+ T := AddMonoidHom.id T + AddMonoidHom.id T
  have hk : Nat.card d.ker ≤ 4 := by
    by_contra! h
    let := Fintype.ofFinite d.ker
    have hle : Fintype.card (Fin 5) ≤ Fintype.card d.ker := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
    apply small (fun i => (e i).val.val)
    · intro i
      exact congrArg (fun x : T => x.val) (show d (e i).val = 0 from (e i).property)
    · exact fun _ _ hij => e.injective (Subtype.ext (Subtype.ext hij))
  let r := Module.finrank ℤ (G ⧸ T)
  let π : G →ₗ[ℤ] (Fin r → ℤ) := (Module.finBasis ℤ (G ⧸ T)).equivFun.toLinearMap.comp T.mkQ
  have onto : Function.Surjective π :=
    (Module.finBasis ℤ (G ⧸ T)).equivFun.surjective.comp T.mkQ_surjective
  choose lift hlift using onto
  let parity (i : Fin m) (j : Fin r) : ZMod 2 := π (P i) j
  let rep (v : Fin r → ZMod 2) := lift (fun j => (v j).val : Fin r → ℤ)
  let half (i : Fin m) := lift (fun j => π (P i) j / 2)
  have residue (i : Fin m) :
      P i - rep (parity i) - (half i + half i) ∈ T := by
    apply (Submodule.Quotient.mk_eq_zero T).mp
    apply (Module.finBasis ℤ (G ⧸ T)).equivFun.injective
    rw [map_zero]
    change π (P i - rep (parity i) - (half i + half i)) = 0
    rw [map_sub, map_sub, map_add]
    unfold rep half
    rw [hlift, hlift]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, parity, ZMod.val_intCast]
    norm_num
    omega
  let t (i : Fin m) : T := ⟨_, residue i⟩
  let code (i : Fin m) : (Fin r → ZMod 2) × (T ⧸ d.range) := (parity i, ↑(t i))
  have hinj : Function.Injective code := by
    intro i j hij
    have hp : parity i = parity j := congrArg Prod.fst hij
    have ht : (↑(t i) : T ⧸ d.range) = ↑(t j) := congrArg Prod.snd hij
    obtain ⟨u, hu⟩ := AddMonoidHom.mem_range.mp (QuotientAddGroup.eq_iff_sub_mem.mp ht)
    have he := congrArg (fun x : T => x.val) hu
    change u.val + u.val = (P i - rep (parity i) - (half i + half i)) -
      (P j - rep (parity j) - (half j + half j)) at he
    rw [hp] at he
    apply sep i j (u.val + half i - half j)
    calc
      _ = (P i - rep (parity j) - (half i + half i)) -
          (P j - rep (parity j) - (half j + half j)) + (half i + half i) -
          (half j + half j) := by abel
      _ = _ := by rw [← he]; abel
  have bound := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_fin, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
    double_index T d] at bound
  exact bound.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) T.finrank_quotient_le) hk)

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1.H1 := by
  intro fg small pack n
  obtain ⟨E, hE, P, sep⟩ := pack (2 ^ n * 4 + 1)
  have : Module.Finite ℤ E.Point := fg E
  refine ⟨E, hE, ?_⟩
  by_contra! h
  have hle := (packing_bound (small E) P sep).trans
    (Nat.mul_le_mul_right 4 (Nat.pow_le_pow_right (by decide) h.le))
  exact Nat.not_succ_le_self _ hle

end OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1_H1_R1
