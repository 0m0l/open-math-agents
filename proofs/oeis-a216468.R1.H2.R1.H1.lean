import OMAReductions.R_oeis_a216468_R1_H2_R1

/-! The six excluded residues at each prime are distinct. The Chinese remainder
theorem combines their complements over any finite collection of primes. -/

namespace OMA.R_oeis_a216468_R1_H2_R1

open Finset

/-- For a prime modulus greater than seven, exactly six residues are excluded. -/
theorem local_count {l b : ℕ} [NeZero l] (hl : l.Prime) (big : 7 < l) (hb : ¬ l ∣ b) :
    (Finset.univ.filter (fun x : ZMod l => ∀ i : Fin 6,
      (210 : ZMod l)*((i.val+1 : ℕ) : ZMod l)*x ≠ (b : ZMod l))).card = l-6 := by
  classical
  let : Fact l.Prime := ⟨hl⟩
  have step0 : (210 : ZMod l) ≠ 0 := by
    change ((210 : ℕ) : ZMod l) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have factors : l ∣ 2*3*5*7 := h
    simp only [hl.dvd_mul] at factors
    rcases factors with ((h | h) | h) | h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  have b0 : (b : ZMod l) ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff ..).mp h)
  let index (i : Fin 6) : ZMod l := ((i.val+1 : ℕ) : ZMod l)
  have vi (i : Fin 6) : (index i).val = i.val+1 := ZMod.val_natCast_of_lt (by omega)
  have nz (i : Fin 6) : index i ≠ 0 := by
    intro h; have := vi i; rw [h] at this; simp at this
  let root (i : Fin 6) := (b : ZMod l)/(210 * index i)
  have eqroot (x : ZMod l) (i : Fin 6) : (210 : ZMod l)*index i*x = b ↔ x = root i := by
    rw [eq_div_iff (mul_ne_zero step0 (nz i)),mul_comm x]
  have inj : Function.Injective root := by
    intro i j e
    have ei := (eqroot _ i).mpr rfl
    have ej := (eqroot _ j).mpr e
    have nonzero : root i ≠ 0 := div_ne_zero b0 (mul_ne_zero step0 (nz i))
    have h := mul_right_cancel₀ nonzero (ei.trans ej.symm)
    have eq := mul_left_cancel₀ step0 h
    apply Fin.ext
    have v := congrArg ZMod.val eq
    rw [vi,vi] at v
    omega
  have avoid : (univ.filter (fun x : ZMod l => ∀ i : Fin 6,
      (210 : ZMod l)*((i.val+1 : ℕ) : ZMod l)*x ≠ (b : ZMod l))) =
      univ \ (univ.image root) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists]
    exact forall_congr' fun i => not_congr ((eqroot x i).trans eq_comm)
  rw [avoid, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ inj]
  simp [ZMod.card]

/-- Reduction modulo pairwise coprime factors turns the complete wheel into a product. -/
theorem wheel_count (S : Finset ℕ) {b : ℕ} (pr : ∀ l ∈ S, l.Prime ∧ 7 < l ∧ ¬ l ∣ b) :
    ((Finset.range (∏ l ∈ S, l)).filter (fun t => ∀ l ∈ S, ∀ i : Fin 6,
      ¬ (210*(i.val+1)*t ≡ b [MOD l]))).card = ∏ l ∈ S, (l-6) := by
  classical
  let W := ∏ l : S, (l : ℕ)
  have hW : W = ∏ l ∈ S, l := Finset.prod_coe_sort S (fun l : ℕ => l)
  have pos : 0 < W := Finset.prod_pos fun l _ => (pr l l.property).1.pos
  let : ∀ l : S, NeZero (l : ℕ) := fun l => ⟨(pr l l.property).1.ne_zero⟩
  let : NeZero W := ⟨pos.ne'⟩
  have cop : Pairwise (Function.onFun Nat.Coprime (fun l : S => (l : ℕ))) := by
    intro l k ne
    apply (pr l l.property).1.coprime_iff_not_dvd.mpr
    intro d
    apply ne (Subtype.ext _)
    exact ((pr k k.property).1.eq_one_or_self_of_dvd _ d).resolve_left (pr l l.property).1.ne_one
  let e := ZMod.prodEquivPi (fun l : S => (l : ℕ)) cop
  let good (l : S) := univ.filter fun x : ZMod (l : ℕ) => ∀ i : Fin 6,
    (210 : ZMod (l : ℕ))*((i.val+1 : ℕ) : ZMod (l : ℕ))*x ≠ (b : ZMod (l : ℕ))
  let P (t : ℕ) := ∀ l ∈ S, ∀ i : Fin 6, ¬ (210*(i.val+1)*t ≡ b [MOD l])
  have goodcast (t : ℕ) : P t ↔ ∀ l : S, e (t : ZMod W) l ∈ good l := by
    simp only [P,good,mem_filter,mem_univ,true_and, e, ZMod.prodEquivPi_apply, map_natCast]
    constructor
    · intro ht l i eq
      apply ht l l.property i
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      push_cast; simpa using eq
    · intro ht l hl i eq
      apply ht ⟨l,hl⟩ i
      have h := (ZMod.natCast_eq_natCast_iff ..).mpr eq
      push_cast at h; simpa using h
  let wheel := (range W).filter P
  let E : wheel ≃ ((l : S) → good l) := {
    toFun := fun t l => ⟨e (t.val : ZMod W) l,(goodcast t.val).mp (mem_filter.mp t.property).2 l⟩
    invFun := fun f =>
      let x := e.symm (fun l => (f l).val)
      ⟨x.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
        (goodcast _).mpr (by
          intro l
          rw [ZMod.natCast_zmod_val]
          dsimp only [x]
          rw [e.apply_symm_apply]
          exact (f l).property)⟩⟩
    left_inv := by
      intro t; apply Subtype.ext
      change (e.symm (e (t.val : ZMod W))).val = t.val
      rw [e.symm_apply_apply]
      exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp t.property).1)
    right_inv := by
      intro f; funext l; apply Subtype.ext
      change e (((e.symm (fun k => (f k).val)).val : ℕ) : ZMod W) l = (f l).val
      rw [ZMod.natCast_zmod_val, e.apply_symm_apply] }
  rw [← hW]
  change wheel.card = _
  rw [← Fintype.card_coe, Fintype.card_congr E, Fintype.card_pi, ← Finset.prod_coe_sort S]
  apply Finset.prod_congr rfl
  intro l _
  rw [Fintype.card_coe]
  exact local_count (pr l l.property).1 (pr l l.property).2.1 (pr l l.property).2.2

end OMA.R_oeis_a216468_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a216468_R1_H2_R1.H1 := by
  intro S b h
  exact OMA.R_oeis_a216468_R1_H2_R1.wheel_count S h
