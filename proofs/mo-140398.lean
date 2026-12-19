import OMAStatements.S_mo_140398
import Mathlib

namespace OMA.P140398

open OMA.S_mo_140398

def cj {d : ℕ} (a : Coeff d) : Coeff d := fun i j => star (a i j)

theorem val_cj {d : ℕ} (a : Coeff d) (t : ℂ) : val (cj a) t = fun j => star (val a (star t) j) := by
  funext j
  simp [val, cj, star_sum, star_mul', star_pow]

theorem topv_cj {d : ℕ} (a : Coeff d) : topv (cj a) = fun j => star (topv a j) := rfl

theorem star_vec_eq_zero {v : V} (h : (fun j => star (v j)) = 0) : v = 0 := by
  funext j
  have := congrFun h j
  simpa using this

theorem conj_cone {d : ℕ} (a : Coeff d) : conjC (cone a) = cone (cj a) := by
  ext v
  simp only [conjC, cone, Set.mem_setOf_eq]
  constructor
  · rintro (⟨t, s, h⟩ | ⟨s, h⟩)
    · left
      refine ⟨star t, star s, ?_⟩
      funext j
      have := congrFun h j
      rw [val_cj]
      simp only [Pi.smul_apply, smul_eq_mul, star_star] at this ⊢
      rw [← star_star (v j), this, star_mul']
    · right
      refine ⟨star s, ?_⟩
      funext j
      have := congrFun h j
      rw [topv_cj]
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [← star_star (v j), this, star_mul']
  · rintro (⟨t, s, h⟩ | ⟨s, h⟩)
    · left
      refine ⟨star t, star s, ?_⟩
      funext j
      have := congrFun h j
      rw [val_cj] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, star_mul', star_star]
    · right
      refine ⟨star s, ?_⟩
      funext j
      have := congrFun h j
      rw [topv_cj] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, star_mul', star_star]

theorem good_cj {d : ℕ} (a : Coeff d) (h : good a) : good (cj a) := by
  obtain ⟨h1, h2, E, hE⟩ := h
  refine ⟨fun h0 => h1 (star_vec_eq_zero (by rw [← topv_cj]; exact h0)),
    fun t h0 => h2 (star t) (star_vec_eq_zero (by rw [← val_cj]; exact h0)),
    E.image star, fun t ht u s hts => ?_⟩
  have ht' : star t ∉ E := by
    intro h; apply ht; exact Finset.mem_image.2 ⟨star t, h, star_star t⟩
  have key : val a (star t) = (star s) • val a (star u) := by
    funext j
    have := congrFun hts j
    rw [val_cj, val_cj] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [← star_star (val a (star t) j), this, star_mul', star_star]
  have := hE (star t) ht' (star u) (star s) key
  simpa using congrArg star this

theorem conj_mem {d : ℕ} (p : Fin (3*d-1) → Fin 3 → ℝ) (C : Set V) (hC : C ∈ curves d p) :
    conjC C ∈ curves d p := by
  obtain ⟨⟨a, ha, rfl⟩, hp⟩ := hC
  refine ⟨⟨cj a, good_cj a ha, conj_cone a⟩, fun i => ?_⟩
  show (fun j => star ((p i j : ℂ))) ∈ cone a
  simpa using hp i

theorem conj_conj (C : Set V) : conjC (conjC C) = C := by
  ext v; simp [conjC]

end OMA.P140398

open OMA.S_mo_140398 OMA.P140398 in
theorem OMA.solution : type_of% @OMA.S_mo_140398.main := by
  intro d N hd p hp S hS hN
  classical
  have hmem : ∀ C ∈ S, conjC C ∈ S := by
    intro C hC
    have h1 : C ∈ curves d p := by rw [← hS]; exact hC
    have h2 := conj_mem p C h1
    rw [← hS] at h2
    exact h2
  have hsum : (∑ C ∈ S.filter (fun C => ¬ conjC C = C), (1 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun C _ => conjC C) ?_ ?_ ?_ ?_
    · intro C _; decide
    · intro C hC _
      exact (Finset.mem_filter.1 hC).2
    · intro C hC
      obtain ⟨hC1, hC2⟩ := Finset.mem_filter.1 hC
      refine Finset.mem_filter.2 ⟨hmem C hC1, ?_⟩
      rw [conj_conj]
      exact fun h => hC2 h.symm
    · intro C _; exact conj_conj C
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have h2 : 2 ∣ (S.filter (fun C => ¬ conjC C = C)).card :=
    (ZMod.natCast_eq_zero_iff _ _).1 hsum
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun C => conjC C = C)
  omega
