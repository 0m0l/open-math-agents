import OMAStatements.S_mo_467051

open OMA.S_mo_467051
open Finset

namespace OMA.P_mo_467051

lemma collision {n : ℕ} (hn : 0 < n) {B : Type} [Fintype B]
    (hb : Fintype.card B = 4^n) (f : (Fin n → Fin 256) → B) :
    ∃ x y, f x = f y ∧ n / 2 < (univ.filter (fun i => x i ≠ y i)).card := by
  classical
  by_contra! h
  let rep (b : B) : Fin n → Fin 256 :=
    if he : ∃ x, f x = b then Classical.choose he else fun _ => 0
  have hr (x : Fin n → Fin 256) : f (rep (f x)) = f x := by
    unfold rep
    rw [dif_pos ⟨x, rfl⟩]
    exact Classical.choose_spec (show ∃ x' : Fin n → Fin 256, f x' = f x from ⟨x, rfl⟩)
  let s (x : Fin n → Fin 256) := univ.filter (fun i => x i ≠ rep (f x) i)
  have hs (x : Fin n → Fin 256) : (s x).card ≤ n / 2 := h x _ (hr x).symm
  let v (x : Fin n → Fin 256) (j : Fin (n / 2)) : Fin 256 :=
    if hj : j.val < (s x).card then x ((s x).equivFin.symm ⟨j.val, hj⟩).val else 0
  let enc (x : Fin n → Fin 256) := (f x, s x, v x)
  have hi : Function.Injective enc := by
    intro x y he
    have hf : f x = f y := congrArg (fun z => z.1) he
    have hss : s x = s y := congrArg (fun z => z.2.1) he
    have hv : v x = v y := congrArg (fun z => z.2.2) he
    funext i
    by_cases hm : i ∈ s x
    · let j : Fin (n / 2) := ⟨((s x).equivFin ⟨i, hm⟩).val, by
          exact lt_of_lt_of_le (Fin.isLt _) (hs x)⟩
      have hj : j.val < (s x).card := ((s x).equivFin ⟨i, hm⟩).isLt
      have hx : v x j = x i := by
        unfold v
        rw [dif_pos hj]
        have heq : (⟨j.val, hj⟩ : Fin (s x).card) = (s x).equivFin ⟨i, hm⟩ := rfl
        rw [heq, Equiv.symm_apply_apply]
      have hy : v y j = y i := by
        unfold v
        have hj' : j.val < (s y).card := hss ▸ hj
        rw [dif_pos hj']
        have heq (t : Finset (Fin n)) (ht : t = s x) (hj'' : j.val < t.card) :
            (t.equivFin.symm ⟨j.val, hj''⟩).val = i := by
          subst t
          change ((s x).equivFin.symm ((s x).equivFin ⟨i, hm⟩)).val = i
          simp
        rw [heq (s y) hss.symm hj']
      rw [← hx, ← hy, hv]
    · have hm' : i ∉ s y := hss ▸ hm
      simp [s] at hm hm'
      rw [hm, hm', hf]
  have hc := Fintype.card_le_of_injective enc hi
  simp only [enc, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, hb,
    Fintype.card_finset] at hc
  have hpow : 256^(n/2) ≤ 16^n := by
    rw [show (256 : ℕ) = 16^2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hle : 4^n * (2^n * 256^(n/2)) ≤ 128^n := by
    calc
      _ ≤ 4^n * (2^n * 16^n) := by gcongr
      _ = _ := by rw [← mul_pow, ← mul_pow]; rfl
  have hlt : 128^n < 256^n := by
    exact Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt hn)
  exact (not_lt_of_ge (hc.trans hle)) hlt

def bucket {p : ℕ} [NeZero p] (a : ZMod p) : Fin 4 :=
  ⟨a.val / (p/4+1), by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    have := a.val_lt
    omega⟩

lemma quarter {p : ℕ} [NeZero p] (a b : ZMod p) (h : bucket a = bucket b) :
    QuarterLift (a-b) := by
  have he : a.val / (p/4+1) = b.val / (p/4+1) := congrArg Fin.val h
  have ha := Nat.mod_add_div a.val (p/4+1)
  have hb := Nat.mod_add_div b.val (p/4+1)
  have hra := Nat.mod_lt a.val (show 0 < p/4+1 by omega)
  have hrb := Nat.mod_lt b.val (show 0 < p/4+1 by omega)
  rw [he] at ha
  have hab : a.val - b.val ≤ p/4 := by omega
  have hba : b.val - a.val ≤ p/4 := by omega
  unfold QuarterLift
  by_cases hab' : b.val ≤ a.val
  · have heq : a-b = ((a.val-b.val : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hab', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [heq, ZMod.valMinAbs_natCast_of_le_half (by omega : a.val-b.val ≤ p/2)]
    simp
    omega
  · have heq : a-b = -((b.val-a.val : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega : a.val ≤ b.val), ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, neg_sub]
    rw [heq, ZMod.natAbs_valMinAbs_neg,
      ZMod.valMinAbs_natCast_of_le_half (by omega : b.val-a.val ≤ p/2)]
    simp
    omega

lemma unitCard (d : ℕ) : Fintype.card (ZMod (2 * 2^d))ˣ = 2^d := by
  rw [ZMod.card_units_eq_totient, show 2 * 2^d = 2^(d+1) by rw [pow_succ, mul_comm],
    Nat.totient_prime_pow_succ Nat.prime_two]
  simp

lemma nonzero {p d : ℕ} [Fact p.Prime] (hp : 257 ≤ p)
    {ζ : ZMod p} (hz : IsPrimitiveRoot ζ (2*2^d))
    (x y : Fin (2^d) → Fin 256) (hne : x ≠ y) :
    ∃ k : (ZMod (2*2^d))ˣ,
      transform ζ (fun i => (x i).val - (y i).val : Fin (2^d) → ℤ)
        (k : ZMod (2*2^d)).val ≠ 0 := by
  classical
  by_contra! h
  let P : Polynomial (ZMod p) := ∑ i : Fin (2^d),
    Polynomial.monomial i.val ((x i).val - (y i).val : ZMod p)
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (f := fun k : (ZMod (2*2^d))ˣ => ζ^(k : ZMod (2*2^d)).val)
    · intro a b he
      apply Units.ext
      apply ZMod.val_injective _
      exact hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he
    · intro k
      simpa only [P, transform, Polynomial.eval_finset_sum, Polynomial.eval_monomial,
        ← pow_mul, Nat.mul_comm, Int.cast_sub, Int.cast_natCast] using h k
    · rw [unitCard]
      have hd : P.natDegree ≤ 2^d - 1 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i _
        exact Polynomial.natDegree_monomial_le _ |>.trans (by have := i.isLt; omega)
      have : 0 < (2:ℕ)^d := by positivity
      omega
  apply hne
  funext i
  have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff i.val) hP
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simp at hc
    apply Fin.ext
    have he := sub_eq_zero.mp hc
    have ev := congrArg ZMod.val he
    simpa [ZMod.val_cast_of_lt (show (x i).val < p by have := (x i).isLt; omega),
      ZMod.val_cast_of_lt (show (y i).val < p by have := (y i).isLt; omega)] using ev
  · intro j _ hj
    have hj' : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp [hj', Ne.symm hj']
  · simp

end OMA.P_mo_467051

open OMA.P_mo_467051

theorem OMA.solution : type_of% @OMA.S_mo_467051.main := by
  classical
  intro p d hp hp' hd
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
    have ho : orderOf (g : ZMod p) = p-1 := by
      rw [orderOf_units, hg, Nat.card_eq_fintype_card, ZMod.card_units]
    refine ⟨(g : ZMod p)^((p-1)/(2*2^d)), IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
    rw [← ho]
    exact orderOf_pow_orderOf_div (by rw [ho]; omega) (by rw [ho]; exact hd)
  · intro ζ hz
    let f (x : Fin (2^d) → Fin 256) (k : (ZMod (2*2^d))ˣ) :=
      bucket (transform ζ (fun i => (x i).val) (k : ZMod (2*2^d)).val)
    obtain ⟨x,y,hxy,hs⟩ := collision (n := 2^d) (by positivity)
      (B := (ZMod (2*2^d))ˣ → Fin 4) (by rw [Fintype.card_fun, Fintype.card_fin, unitCard]) f
    let z (i : Fin (2^d)) : ℤ := (x i).val - (y i).val
    refine ⟨z, ?_, ?_, ?_, ?_⟩
    · intro i
      have := (x i).isLt
      have := (y i).isLt
      dsimp [z]
      omega
    · convert hs using 2
      ext i
      simp [support, z, sub_eq_zero, Fin.ext_iff]
    · intro k
      have he : transform ζ z (k : ZMod (2*2^d)).val =
          transform ζ (fun i => (x i).val) (k : ZMod (2*2^d)).val -
          transform ζ (fun i => (y i).val) (k : ZMod (2*2^d)).val := by
        simp [transform, z, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [he]
      exact quarter _ _ (congrFun hxy k)
    · apply nonzero hp' hz x y
      intro h
      subst y
      simp at hs
