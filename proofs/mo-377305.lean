import OMAStatements.S_mo_377305
import Mathlib

-- Problem: mo-377305
-- Upstream: https://mathoverflow.net/questions/377305
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_377305
open OMA.S_mo_377305

variable {R M : Type} [CommRing R] [AddCommGroup M]

lemma sm (r : Nat) (f : Fin r → M) : sumFinM r f = ∑ i, f i := by
  induction r with
  | zero => simp [sumFinM]
  | succ r ih => rw [sumFinM, ih, Fin.sum_univ_castSucc]; rfl

lemma sr (r : Nat) (f : Fin r → R) : sumFinR r f = ∑ i, f i := by
  induction r with
  | zero => simp [sumFinR]
  | succ r ih => rw [sumFinR, ih, Fin.sum_univ_castSucc]; rfl

def action (A : RModAction R M) (a : R) : M →+ M where
  toFun := A.smul a
  map_add' := A.smul_add a
  map_zero' := by
    have h := A.smul_add a 0 0
    simpa using h

lemma universal (r l : Nat) (A : RModAction R M) (ψ : (Fin r → ℤ) → M)
    (H : IsLAdicRing R l) (T : IsLTorsionFreeMod l A) (Z : IsZLinear A ψ)
    (S : IsLSaturated r l A ψ) :
    Function.Injective (tateExtension r A ψ) ∧
    ∀ c y, tateExtension r A ψ c = A.smul (l : R) y →
      ∀ i, ∃ q : R, c i = (l : R) * q := by
  let F := tateExtension r A ψ
  let L := action A (l : R)
  have addF (c d : Fin r → R) : F (c + d) = F c + F d := by
    simp only [F, tateExtension, sm, Pi.add_apply, A.add_smul, Finset.sum_add_distrib]
  have mulF (c : Fin r → R) : F (fun i => (l : R) * c i) = L (F c) := by
    simp only [F, tateExtension, sm, map_sum, A.mul_smul]
    rfl
  have sat (c : Fin r → R) (y : M) (h : F c = L y) :
      ∀ i, ∃ q : R, c i = (l : R) * q := by
    choose a q hq using fun i => H.residue_decomp (c i)
    have e : c = (fun i => (a i : R)) + (fun i => (l : R) * q i) := funext hq
    rw [e, addF, mulF] at h
    have ha : ψ a = L (y - F q) := by
      rw [map_sub, Z a]
      exact eq_sub_of_add_eq h
    intro i
    obtain ⟨b, hb⟩ := S a ⟨_, ha⟩ i
    exact ⟨(b : R) + q i, by rw [hq, hb, Int.cast_mul, Int.cast_natCast, mul_add]⟩
  have div (n : ℕ) (c : Fin r → R) (h : F c = 0) :
      ∀ i, ∃ q : R, c i = (l : R) ^ n * q := by
    induction n generalizing c with
    | zero => exact fun i => ⟨c i, by simp⟩
    | succ n ih =>
      choose d hd using sat c 0 (h.trans (map_zero L).symm)
      rw [show c = fun i => (l : R) * d i from funext hd, mulF] at h
      intro i
      obtain ⟨q, hq⟩ := ih d (T _ h) i
      exact ⟨q, by rw [hd, hq, pow_succ', mul_assoc]⟩
  refine ⟨?_, sat⟩
  intro c d h
  have hz : F (c - d) = 0 := by
    apply add_right_cancel (b := F d)
    rw [← addF, sub_add_cancel, zero_add]
    exact h
  exact sub_eq_zero.mp (funext fun i => H.l_hausdorff _ fun n => div n _ hz i)

lemma kernel (g : ℕ) (hg : 2 ≤ g) (ho : (1 : R) ≠ 0) (c : Fin g → R) :
    ∃ v : Fin g → R × R, (∃ i, v i ≠ (0, 0)) ∧ projTateMap g R c v = (0, 0) := by
  let i : Fin g := ⟨0, by omega⟩
  let j : Fin g := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  by_cases h : c i = 0
  · refine ⟨fun k => (if k = i then 1 else 0, 0), ⟨i, by simp [ho]⟩, ?_⟩
    simp [projTateMap, sr, h]
  refine ⟨fun k => ((if k = j then c i else 0) - (if k = i then c j else 0), 0),
    ⟨j, by simp [hij.symm, h]⟩, ?_⟩
  simp [projTateMap, sr, mul_sub, Finset.sum_sub_distrib, mul_comm (c j) (c i)]

variable {l : ℕ}

lemma extP {x y : OMA.S_mo_377305.PadicInt l} (h : ∀ n, x.digit n = y.digit n) : x = y := by
  cases x
  cases y
  congr
  exact funext h

lemma atZero (x : OMA.S_mo_377305.PadicInt l) : x.digit 0 = 0 := by
  have h := x.bound 0
  simp at h
  omega

lemma shift (hl : 1 ≤ l) (x : OMA.S_mo_377305.PadicInt l) :
    ∃ q : OMA.S_mo_377305.PadicInt l, ∀ n, x.digit (n+1) = x.digit 1 + (l : ℤ) * q.digit n := by
  have hp : (0 : ℤ) < l := by omega
  have res := x.bound 1
  rw [pow_one] at res
  have pw (n : ℕ) : ((l ^ (n+1) : ℕ) : ℤ) = (l : ℤ) * ↑(l ^ n : ℕ) := by
    rw [pow_succ', Nat.cast_mul]
  have ex (n : ℕ) : ∃ t : ℤ, x.digit (n+1) = x.digit 1 + (l : ℤ) * t := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨b, hb⟩ := x.compat (n+1)
      rw [pw, mul_assoc] at hb
      exact ⟨t + ↑(l ^ n : ℕ) * b, by rw [mul_add]; omega⟩
  choose q hq using ex
  refine ⟨⟨q, ?_, ?_⟩, hq⟩
  · intro n
    have hn := x.bound (n+1)
    rw [pw, hq] at hn
    constructor
    · by_contra! h
      have := mul_le_mul_of_nonneg_left (show q n ≤ -1 by omega) hp.le
      rw [mul_neg_one] at this
      omega
    · exact lt_of_mul_lt_mul_left (by omega : (l : ℤ) * q n < (l : ℤ) * ↑(l ^ n : ℕ)) hp.le
  · intro n
    obtain ⟨b, hb⟩ := x.compat (n+1)
    rw [pw, hq (n+1), hq n, add_sub_add_left_eq_sub, ← mul_sub, mul_assoc] at hb
    exact ⟨b, mul_left_cancel₀ hp.ne' hb⟩

lemma vanish (hl : 1 ≤ l) (n : ℕ) (x : OMA.S_mo_377305.PadicInt l) :
    (OMA.S_mo_377305.PadicInt.scaleLPow l hl n x).digit n = 0 := by
  induction n with
  | zero => exact atZero x
  | succ n ih =>
    change (l : ℤ) * (OMA.S_mo_377305.PadicInt.scaleLPow l hl n x).digit n = 0
    rw [ih, mul_zero]

end OMA.Aux_mo_377305

open OMA.Aux_mo_377305 OMA.S_mo_377305

theorem OMA.solution : type_of% @OMA.S_mo_377305.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r l R M _ _ A ψ H T Z S
    obtain ⟨inj, sat⟩ := universal r l A ψ H T Z S
    exact ⟨fun _ _ h => inj h, sat⟩
  · intro g R _ hg ho
    refine ⟨?_, fun f => kernel g hg ho (fun i => (f i : R))⟩
    intro c d h
    funext j
    have e := congrArg Prod.fst (congrFun h (fun i => (if i = j then 1 else 0, 0)))
    simpa [projTateMap, sr] using e
  intro l hl
  have hp : 1 ≤ l := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x h
    apply extP
    intro n
    have e := congrArg (fun z : OMA.S_mo_377305.PadicInt l => z.digit (n+1)) h
    change (l : ℤ) * x.digit n = 0 at e
    exact (mul_eq_zero.mp e).resolve_left (by omega)
  · intro x h
    apply extP
    intro n
    obtain ⟨q, hq⟩ := h n
    rw [hq]
    exact vanish hp n q
  · intro x
    obtain ⟨q, hq⟩ := shift hp x
    refine ⟨q, extP ?_⟩
    intro n
    cases n with
    | zero => exact (atZero x).trans (atZero _).symm
    | succ n =>
      have b := x.bound (n+1)
      have hr := x.bound 1
      rw [pow_one] at hr
      have le : l ≤ l ^ (n+1) := Nat.le_self_pow (by omega) l
      change x.digit (n+1) = (x.digit 1 % ↑(l ^ (n+1) : ℕ) +
        (l : ℤ) * q.digit n) % ↑(l ^ (n+1) : ℕ)
      rw [Int.emod_eq_of_lt hr.1 (by omega), ← hq, Int.emod_eq_of_lt b.1 b.2]
  · intro a
    let x := OMA.S_mo_377305.PadicInt.ofInt l hp a
    have eq : x.digit 1 = a % (l : ℤ) := by
      change a % ↑(l ^ 1 : ℕ) = _
      rw [pow_one]
    rw [Int.dvd_iff_emod_eq_zero, ← eq]
    constructor
    · rintro ⟨q, hq⟩
      change x = _ at hq
      rw [hq]
      change (l : ℤ) * q.digit 0 = 0
      rw [atZero, mul_zero]
    · intro h
      obtain ⟨q, hq⟩ := shift hp x
      refine ⟨q, extP ?_⟩
      intro n
      cases n with
      | zero => exact atZero x
      | succ n =>
        change x.digit (n+1) = (l : ℤ) * q.digit n
        rw [hq, h, zero_add]
