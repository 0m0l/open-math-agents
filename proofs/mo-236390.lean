import OMAStatements.S_mo_236390
import Mathlib
namespace OMA.S_mo_236390
private def rv {n : ℕ} (s : Fin n → Fin n) := fun i => (s i).rev
private theorem counts {n : ℕ} (s : Fin n → Fin n) (h : Function.Injective s) : invs s + invs (rv s) = invs (id : Fin n → Fin n) + ((Finset.univ : Finset (Fin n × Fin n)).filter fun z => z.1 < z.2).card := by
 classical
 unfold invs rv
 rw [← Finset.card_union_of_disjoint]
 · have hz : ((Finset.univ : Finset (Fin n × Fin n)).filter fun z => z.1 < z.2 ∧ id z.2 < id z.1) = ∅ := by ext; simp; omega
   rw [hz]; simp only [Finset.card_empty, zero_add]; congr 1; ext z
   simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_lt_rev]
   constructor
   · tauto
   · intro hz; have hn := h.ne (ne_of_lt hz); rcases lt_or_gt_of_ne hn with hh|hh <;> tauto
 · rw [Finset.disjoint_left]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_lt_rev]; intro z h1 h2; exact (asymm h1.2 h2.2)
private theorem weight {n : ℕ} {p : ℝ} (hp : p ≠ 0) (s : Fin n → Fin n) : alt p (rv s) = (((-p : ℝ) : ℂ) ^ (invs (id : Fin n → Fin n) + ((Finset.univ : Finset (Fin n × Fin n)).filter fun z => z.1 < z.2).card)) * alt p⁻¹ s := by
 classical
 have hi : Function.Injective (rv s) ↔ Function.Injective s := Fin.revPerm.injective.of_comp_iff s
 unfold alt
 split_ifs with h k k
 · rw [← counts s k, pow_add]; push_cast; rw [← inv_neg, inv_pow]; field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast hp]
 · exact False.elim (k (hi.mp h))
 · exact False.elim (h (hi.mpr k))
 · simp
private theorem go {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {x : Matrix (Fin n) (Fin n) A} {p : ℝ} (hp : p ≠ 0) (h : SL p x) : SL p⁻¹ (flip x) := by
 obtain ⟨a,b,c,d,e⟩ := h
 have swap {u v : A} (hh : u = (p : ℂ) • v) : v = ((p⁻¹ : ℝ) : ℂ) • u := by rw [hh, smul_smul]; push_cast; simp [hp]
 refine ⟨fun i j l h => swap (a _ _ _ (Fin.rev_lt_rev.mpr h)), fun i k j h => swap (b _ _ _ (Fin.rev_lt_rev.mpr h)), fun i k j l h g => (c _ _ _ _ (Fin.rev_lt_rev.mpr h) (Fin.rev_lt_rev.mpr g)).symm, ?_, ?_⟩
 · intro i k j l h g; unfold flip; rw [← neg_sub (x k.rev l.rev * _)]; rw [d _ _ _ _ (Fin.rev_lt_rev.mpr h) (Fin.rev_lt_rev.mpr g), c _ _ _ _ (Fin.rev_lt_rev.mpr h) (Fin.rev_lt_rev.mpr g)]; simp [← neg_smul, ← Complex.ofReal_neg]
 · intro t
   let E : (Fin n → Fin n) ≃ (Fin n → Fin n) := ⟨rv,rv,fun s => by funext i; simp [rv],fun s => by funext i; simp [rv]⟩
   have ht := e (rv t)
   rw [← E.sum_comp] at ht
   change (∑ s, alt p (rv s) • _) = _ at ht
   simp_rw [weight hp, mul_smul] at ht
   rw [← Finset.smul_sum] at ht
   exact (smul_right_injective _ (pow_ne_zero _ (by exact_mod_cast neg_ne_zero.mpr hp))) ht
private theorem ff {n : ℕ} {A : Type*} (x : Matrix (Fin n) (Fin n) A) : flip (flip x) = x := by ext; simp [flip]
private theorem un {n : ℕ} {A : Type*} [Ring A] [StarRing A] (x y : Matrix (Fin n) (Fin n) A) (h : x*y=1) : flip x * flip y = 1 := by
 ext i j; have H := congrFun (congrFun h i.rev) j.rev
 rw [Matrix.mul_apply]; unfold flip
 have hs : (∑ k : Fin n, x i.rev k.rev * y k.rev j.rev) = ∑ k : Fin n, x i.rev k * y k j.rev := by
   exact (Equiv.sum_comp Fin.revPerm (fun k : Fin n => x i.rev k * y k j.rev))
 rw [hs]
 simpa [Matrix.mul_apply, Matrix.one_apply] using H
end OMA.S_mo_236390
open OMA.S_mo_236390
theorem OMA.solution : type_of% @OMA.S_mo_236390.main := by
 intro n hn p hp
 have h : p ≠ 0 := by linarith
 refine ⟨_, rfl, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hp⟩, ?_, ?_, fun _ => ff⟩
 · intro A _ _ x; exact ⟨go h, fun hx => by simpa [ff] using go (inv_ne_zero h) hx⟩
 · intro A _ _ _ x
   have imp {r : ℝ} (hr : r ≠ 0) {y : Matrix (Fin n) (Fin n) A} (hy : SU r y) : SU r⁻¹ (OMA.S_mo_236390.flip y) := ⟨go hr hy.1, un _ _ hy.2.1, un _ _ hy.2.2⟩
   exact ⟨imp h, fun hx => by simpa [ff] using imp (inv_ne_zero h) hx⟩
