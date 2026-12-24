import OMAStatements.S_mo_353169
import Mathlib

-- Problem: mo-353169
-- Upstream: https://mathoverflow.net/questions/353169
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_353169
namespace OMA.Aux_mo_353169

lemma inv (r : ℕ) (v : List ℕ) : flipAt r (flipAt r v) = v := by
  induction r generalizing v with
  | zero => match v with
    | [] | 0 :: _ | 1 :: _ | (_+2) :: _ => rfl
  | succ r ih => match v with
    | [] | (_+1) :: _ => rfl
    | 0 :: t => simp [flipAt, ih]

lemma len (r : ℕ) (v : List ℕ) : (flipAt r v).length = v.length := by
  induction r generalizing v with
  | zero => match v with
    | [] | 0 :: _ | 1 :: _ | (_+2) :: _ => rfl
  | succ r ih => match v with
    | [] | (_+1) :: _ => rfl
    | 0 :: t => simp [flipAt, ih]

lemma bound {q : ℕ} (hq : 2 ≤ q) (r : ℕ) (v : List ℕ)
    (h : ∀ x ∈ v, x < q) : ∀ x ∈ flipAt r v, x < q := by
  induction r generalizing v with
  | zero => match v with
    | [] | (_+2) :: _ => exact h
    | 0 :: t | 1 :: t => simp [flipAt] at *; grind
  | succ r ih => match v with
    | [] | (_+1) :: _ => exact h
    | 0 :: t =>
      simp [flipAt] at h ⊢
      exact ⟨h.1, ih t h.2⟩

lemma valid {q : ℕ} (hq : 2 ≤ q) (r : ℕ) (v : List ℕ)
    (h : IsTreeVertex q v) : IsTreeVertex q (flipAt (r+1) v) := by
  match v with
  | [] | (_+1) :: _ => exact h
  | 0 :: t =>
    simp only [flipAt, IsTreeVertex] at h ⊢
    exact ⟨h.1, bound hq r t h.2⟩

lemma extChild (r : ℕ) (v : List ℕ) (c : ℕ) :
    ∃ d, flipAt r (v ++ [c]) = flipAt r v ++ [d] := by
  induction r generalizing v with
  | zero =>
    match v with
    | [] => match c with
      | 0 => exact ⟨1, rfl⟩
      | 1 => exact ⟨0, rfl⟩
      | n+2 => exact ⟨n+2, rfl⟩
    | 0 :: _ | 1 :: _ | (_+2) :: _ => exact ⟨c, rfl⟩
  | succ r ih =>
    match v with
    | [] =>
      cases c with
      | zero => cases r <;> exact ⟨0, rfl⟩
      | succ n => exact ⟨n+1, rfl⟩
    | (_+1) :: _ => exact ⟨c, rfl⟩
    | 0 :: t => simpa [flipAt] using ih t

lemma small (r : ℕ) (v : List ℕ) (h : v.length ≤ r) : flipAt r v = v := by
  induction r generalizing v with
  | zero => simp at h; subst v; rfl
  | succ r ih => match v with
    | [] | (_+1) :: _ => rfl
    | 0 :: t => simp [flipAt, ih t (by simpa using h)]

lemma moved (r : ℕ) : flipAt r (List.replicate r 0 ++ [0]) ≠ List.replicate r 0 ++ [0] := by
  induction r with
  | zero => decide
  | succ r ih => simpa [List.replicate_succ, flipAt] using ih

lemma fixed (r : ℕ) (f : ℕ → ℕ) (h : f 0 ≠ 0) : flipEnd (r+1) f = f := by
  have e : allZeroBefore (r+1) f = false := by
    induction r with
    | zero => simp [allZeroBefore, h]
    | succ r ih => rw [allZeroBefore, ih, Bool.and_false]
  funext i
  simp [flipEnd, e]


def crossP (x y : P1Pt) := x.1*y.2 - y.1*x.2

lemma rigid (M : IntMat2) (x y z : P1Pt)
    (a : ¬ P1Eq x y) (b : ¬ P1Eq x z) (c : ¬ P1Eq y z)
    (hx : P1Eq (pgl2Act M x) x) (hy : P1Eq (pgl2Act M y) y)
    (hz : P1Eq (pgl2Act M z) z) (t : P1Pt) : P1Eq (pgl2Act M t) t := by
  have hn : crossP x y * crossP x z * crossP y z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr a) (sub_ne_zero.mpr b)) (sub_ne_zero.mpr c)
  apply mul_left_cancel₀ hn
  simp only [P1Eq, pgl2Act] at hx hy hz ⊢
  simp only [crossP]
  linear_combination
    (y.1*z.2-z.1*y.2)*(t.1*y.2-y.1*t.2)*(t.1*z.2-z.1*t.2)*hx -
    (x.1*z.2-z.1*x.2)*(t.1*x.2-x.1*t.2)*(t.1*z.2-z.1*t.2)*hy +
    (x.1*y.2-y.1*x.2)*(t.1*x.2-x.1*t.2)*(t.1*y.2-y.1*t.2)*hz

lemma sphere (q r : ℕ) (v : List ℕ) :
    v ∈ sphereVerts q r ↔ IsTreeVertex q v ∧ v.length = r := by
  induction r generalizing v with
  | zero => cases v <;> simp [sphereVerts, IsTreeVertex]
  | succ r ih =>
    cases r with
    | zero =>
      match v with
      | [] | [_] | _ :: _ :: _ => simp [sphereVerts, IsTreeVertex]
    | succ r =>
      rw [sphereVerts]
      simp only [List.mem_flatMap, List.mem_map, List.mem_range, ih]
      induction v using List.reverseRecOn with
      | nil => simp
      | append_singleton l a _ =>
        have e (w : List ℕ) (b : ℕ) : w ++ [b] = l ++ [a] ↔ w = l ∧ b = a := by
          constructor
          · intro h
            simpa [and_comm] using congrArg List.reverse h
          · rintro ⟨rfl, rfl⟩; rfl
        simp only [e, exists_eq_right_right, and_assoc]
        cases l <;> simp [IsTreeVertex]; grind

lemma size (q r : ℕ) : (sphereVerts q (r+1)).length = (q+1)*q^r := by
  induction r with
  | zero => simp [sphereVerts]
  | succ r ih =>
    simp [sphereVerts, List.length_flatMap, List.map_const', List.sum_replicate,
      ih, pow_succ, mul_assoc]

lemma fact (n : ℕ) : natFact n = n.factorial := by
  induction n <;> simp_all [natFact, Nat.factorial_succ]


lemma conv (p : ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    (seriesMul p f g n : ZMod p) =
      ∑ i ∈ Finset.range (n+1), (f i : ZMod p) * (g (n-i) : ZMod p) := by
  unfold seriesMul
  rw [ZMod.intCast_mod]
  generalize n+1 = m
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Int.cast_add, ih, Int.cast_mul, Finset.sum_range_succ]

lemma subcast (p k : ℕ) (c : ℤ) (f : ℕ → ℤ) (i : ℕ) :
    (seriesSubst p k c f i : ZMod p) =
      if i = k then (f k : ZMod p) + c * (f 1 : ZMod p) else (f i : ZMod p) := by
  unfold seriesSubst
  rw [ZMod.intCast_mod]
  split <;> simp

lemma prodSub (p k : ℕ) (hk : 2 ≤ k) (f g : ℕ → ℤ) :
    SeriesEqMod p (k+1) (seriesSubst p k 1 (seriesMul p f g))
      (seriesMul p (seriesSubst p k 1 f) (seriesSubst p k 1 g)) := by
  intro n hn
  rw [← ZMod.intCast_eq_intCast_iff', subcast, conv]
  by_cases h : n = k
  · subst n
    rw [if_pos rfl, conv, conv, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have mid : ∑ i ∈ Finset.range k, (seriesSubst p k 1 f i : ZMod p) *
        (seriesSubst p k 1 g (k-i) : ZMod p) =
        (∑ i ∈ Finset.range k, (f i : ZMod p) * (g (k-i) : ZMod p)) +
          (f 0 : ZMod p) * (g 1 : ZMod p) := by
      obtain _ | m := k
      · omega
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have same : ∀ i ∈ Finset.range m,
          (seriesSubst p (m+1) 1 f (i+1) : ZMod p) *
          (seriesSubst p (m+1) 1 g (m+1-(i+1)) : ZMod p) =
          (f (i+1) : ZMod p) * (g (m+1-(i+1)) : ZMod p) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [subcast, subcast, if_neg (by omega), if_neg (by omega)]
      rw [Finset.sum_congr rfl same]
      simp [subcast]
      ring
    rw [Finset.sum_range_succ, mid]
    simp [subcast, show 0 ≠ k by omega]
    ring
  · rw [if_neg h, conv, conv]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [subcast, subcast, if_neg (by omega), if_neg (by omega)]


end OMA.Aux_mo_353169
open OMA.Aux_mo_353169

theorem OMA.solution : type_of% @OMA.S_mo_353169.main := by
  refine ⟨?_, ?_, sphere, ?_, ?_, ?_, ?_, ?_⟩
  · intro q R hq hr
    obtain _ | r := R
    · omega
    have ch (u v : List ℕ) (h : IsChild q u v) :
        IsChild q (flipAt (r+1) u) (flipAt (r+1) v) := by
      obtain ⟨hu, hv, c, rfl⟩ := h
      exact ⟨valid hq r u hu, valid hq r _ hv, extChild _ u c⟩
    have adj (u v : List ℕ) (h : IsAdj q u v) :
        IsAdj q (flipAt (r+1) u) (flipAt (r+1) v) :=
      h.imp (ch u v) (ch v u)
    refine ⟨inv _, fun v => by rw [vertexType, vertexType, len], valid hq r,
      fun u v => ⟨adj u v, fun h => by simpa only [inv] using adj _ _ h⟩,
      small _, ⟨?_, moved _⟩, ?_⟩
    · simp [List.replicate_succ, IsTreeVertex, List.mem_replicate]; grind
    · refine ⟨fun _ => 1, fun i => if i = 0 then 1 else 0,
        fun i => if i = 0 then 2 else 0, fun _ => 0,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, fixed r _ (by decide),
        fixed r _ (by decide), fixed r _ (by decide), ?_⟩
      · exact ⟨Nat.lt_succ_of_le (Nat.le_of_lt hq), fun _ _ => hq⟩
      · simp [IsEnd]; grind
      · simp [IsEnd]; grind
      · exact ⟨Nat.zero_lt_succ _, fun _ _ => Nat.lt_trans Nat.zero_lt_one hq⟩
      · intro h; exact absurd (congrFun h 1) (by decide)
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h
        have e (i : ℕ) : allZeroBefore i (fun _ => 0) = true := by
          induction i <;> simp_all only [allZeroBefore, decide_true, Bool.true_and]
        simpa [flipEnd, e] using congrFun h (r+1)
  · intro M hd x y z a b c hx hy hz
    have H := rigid M x y z a b c hx hy hz
    refine ⟨?_, H⟩
    have h₁ := H (0,1)
    have h₂ := H (1,0)
    have h₃ := H (1,1)
    simp [P1Eq, pgl2Act] at h₁ h₂ h₃
    simp [intMat2Det, h₁] at hd
    exact ⟨h₁, h₂.symm, by omega, hd.1⟩
  · rintro q (_ | r) h
    · omega
    exact size q r
  · rintro p (_ | _ | r) hp hr
    · omega
    · omega
    rw [size, fact]
    have h : p ≤ p.factorial := Nat.self_le_factorial p
    have hpow : 2 ≤ p^(r+1) := hp.trans (Nat.le_self_pow (by omega) p)
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega : 1 < p)
      (show 3 < (p+1)*p^(r+1) by nlinarith)) (Nat.pow_le_pow_left h _)
  · rintro (_ | _ | n) h
    · omega
    · omega
    rw [fact, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have H : 2 ≤ n.factorial := Nat.factorial_le (show 2 ≤ n by omega)
    rw [Nat.mul_sub_left_distrib]
    apply lt_of_le_of_lt (Nat.sub_le _ _)
    nlinarith [Nat.mul_le_mul_left ((n+3)*(n+2)*(n+1)) H]
  · intro σ h0 h1 ha hm x
    let F : ℚ →+* ℚ := ⟨⟨⟨σ, h1⟩, hm⟩, h0, ha⟩
    change F x = x
    simp
  · intro p k hp hk
    have ne : 1 ≠ k := by omega
    refine ⟨?_, prodSub p k hk, ?_, ?_, ?_⟩
    · intro f g i _
      rw [← ZMod.intCast_eq_intCast_iff']
      by_cases h : i = k <;> simp [subcast, seriesAdd, ZMod.intCast_mod, h]; ring
    · intro f
      constructor <;> intro i _ <;> rw [← ZMod.intCast_eq_intCast_iff'] <;>
        by_cases h : i = k <;> simp [subcast, ne, h]
    · intro f i hi
      simp [seriesSubst, hi.ne]
    · intro h
      have e := h k (by omega)
      have one : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt (by decide) (by omega)
      simp [seriesSubst, seriesT, Ne.symm ne, one] at e

