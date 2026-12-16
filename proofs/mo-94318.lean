import OMAStatements.S_mo_94318
import Mathlib

-- Problem: mo-94318
-- Upstream: https://mathoverflow.net/questions/94318
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_94318
open OMA.S_mo_94318

lemma sf (d : ℕ) (f : Fin d → ℤ) : sumFin d f = ∑ i, f i := by
  induction d with
  | zero => simp [sumFin]
  | succ d ih => rw [sumFin, ih, Fin.sum_univ_castSucc f]; rfl

variable {a n : ℕ}
lemma r0 (k : Fin (a+1)) :
    rayVec (a+1) n 0 k = if k = Fin.last a then -1 else 0 := by
  simp [rayVec, Fin.ext_iff]

lemma rm (i : Fin a) (k : Fin (a+1)) :
    rayVec (a+1) n i.castSucc.succ k = if k = i.castSucc then 1 else 0 := by
  simp [rayVec, Fin.ext_iff, i.isLt.ne]

lemma rl (k : Fin (a+1)) :
    rayVec (a+1) n (Fin.last a).succ k = if k = Fin.last a then (n : ℤ) else -1 := by
  simp [rayVec, Fin.ext_iff]

lemma comb (c : Fin (a+1+1) → ℤ) (k : Fin (a+1)) :
    sumFin (a+1+1) (fun j => c j * rayVec (a+1) n j k) =
    if k = Fin.last a then -c 0 + c (Fin.last a).succ * n
    else c k.succ - c (Fin.last a).succ := by
  rw [sf, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [-Fin.succ_last, r0, rm, rl, ne_of_gt (Fin.castSucc_lt_last _)]
  · simp [-Fin.succ_last, r0, rm, rl, Fin.castSucc_ne_last, sub_eq_add_neg]

lemma dots (m : Fin (a+1) → ℤ) :
    dotInt m (rayVec (a+1) n 0) = -m (Fin.last a) ∧
    (∀ i : Fin a, dotInt m (rayVec (a+1) n i.castSucc.succ) = m i.castSucc) ∧
    dotInt m (rayVec (a+1) n (Fin.last a).succ) =
      -(∑ i : Fin a, m i.castSucc) + m (Fin.last a) * n := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · simp [dotInt, sf, r0]
  · simp [dotInt, sf, rm]
  · unfold dotInt
    rw [sf, Fin.sum_univ_castSucc]
    simp [-Fin.succ_last, rl, Fin.castSucc_ne_last]

lemma convex (ha : 1 ≤ a) (hn : 1 ≤ n) (i : Fin (a+1+1)) :
    (∀ j, j ≠ i → dotInt (mCone (a+1) n i) (rayVec (a+1) n j) = coneDenom n i) ∧
    dotInt (mCone (a+1) n i) (rayVec (a+1) n i) < coneDenom n i := by
  have aux (i : Fin (a+1+1)) := dots (n := n) (mCone (a+1) n i)
  refine Fin.cases ?_ (fun t => ?_) i
  · obtain ⟨z,m,l⟩ := aux 0
    constructor
    · intro j
      refine Fin.cases (by simp) (fun t => ?_) j
      refine Fin.lastCases ?_ (fun k => ?_) t
      · simp [-Fin.succ_last, l, mCone, coneDenom, fun k : Fin a => k.isLt.ne]; ring
      · simp [-Fin.succ_last, m, mCone, coneDenom, k.isLt.ne]
    · simp [-Fin.succ_last, z, mCone, coneDenom]; omega
  refine Fin.lastCases ?_ (fun k => ?_) t
  · obtain ⟨z,m,l⟩ := aux (Fin.last a).succ
    constructor
    · intro j
      refine Fin.cases ?_ (fun b => ?_) j
      · simp [-Fin.succ_last, z, mCone, coneDenom]
      refine Fin.lastCases (by simp) (fun b => ?_) b
      simp [-Fin.succ_last, m, mCone, coneDenom, b.isLt.ne]
    · simp [-Fin.succ_last, l, mCone, coneDenom, fun k : Fin a => k.isLt.ne]; omega
  · obtain ⟨z,m,l⟩ := aux k.castSucc.succ
    constructor
    · intro j
      refine Fin.cases ?_ (fun b => ?_) j
      · simp [-Fin.succ_last, z, mCone, coneDenom, k.isLt.ne]
      refine Fin.lastCases ?_ (fun b => ?_) b
      · have s : (∑ b : Fin a, mCone (a+1) n k.castSucc.succ b.castSucc) =
            (a : ℤ) - (n + (a : ℤ) + 1) := by
          calc
            _ = ∑ b : Fin a, (1 - if b = k then ((n : ℤ) + a + 1) else 0) := by
              apply Finset.sum_congr rfl
              intro b _
              simp [mCone, k.isLt.ne, b.isLt.ne, Fin.ext_iff]
              split <;> ring
            _ = _ := by simp [Finset.sum_sub_distrib]
        rw [l, s]
        simp [mCone, coneDenom, k.isLt.ne]
        intros; ring
      · intro h
        have h' : b.val ≠ k.val := fun e => h (by rw [Fin.ext e])
        simp [-Fin.succ_last, m, mCone, coneDenom, b.isLt.ne, k.isLt.ne, h']
    · simp [-Fin.succ_last, m, mCone, coneDenom, k.isLt.ne]; omega

lemma span (i : Fin (a+1+1)) (hi : i.val ≠ 0) (w : Fin (a+1) → ℤ) :
    InConeZSpan (a+1) n i w := by
  let c (t : ℤ) : Fin (a+1+1) → ℤ :=
    Fin.cons (t * n - w (Fin.last a))
      (fun k : Fin (a+1) => if k = Fin.last a then t else w k + t)
  have hc (t : ℤ) (k : Fin (a+1)) :
      sumFin (a+1+1) (fun j => c t j * rayVec (a+1) n j k) = w k := by
    rw [comb]
    by_cases h : k = Fin.last a
    · subst k
      simp [-Fin.succ_last, c]
    · simp [-Fin.succ_last, c, h]
  revert hi
  refine Fin.cases (by simp) (fun k _ => ?_) i
  by_cases h : k = Fin.last a
  · exact ⟨c 0, by simp [-Fin.succ_last, c, h], hc 0⟩
  · exact ⟨c (-w k), by simp [c, h], hc _⟩

lemma rays (k : Fin (a+1)) :
    sumFin (a+1) (fun j => rayVec (a+1) n j.succ k) =
      (n : ℤ) * blowupRay (a+1) k := by
  rw [sf, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [-Fin.succ_last, rm, rl, ne_of_gt (Fin.castSucc_lt_last _), blowupRay]
  · simp [-Fin.succ_last, rm, rl, Fin.castSucc_ne_last, blowupRay, i.isLt.ne]

lemma disc (w : Fin (a+1) → ℤ) :
    scaledLogDiscrep (a+1) n w =
      (∑ i : Fin a, (n : ℤ) * w i.castSucc) + ((a : ℤ)+1)*w (Fin.last a) := by
  unfold scaledLogDiscrep dotInt
  rw [sf, Fin.sum_univ_castSucc]
  simp [mCone, fun i : Fin a => i.isLt.ne]

lemma exceptional (d n : ℕ) (hd : 2 ≤ d) :
    InSigma0 d n (blowupRay d) ∧ NonZeroVec (blowupRay d) ∧
    scaledLogDiscrep d n (blowupRay d) = Int.ofNat d := by
  obtain _|a := d
  · omega
  refine ⟨⟨fun k _ => ?_, fun k l _ _ => ?_⟩, ⟨Fin.last a, ?_⟩, ?_⟩
  · unfold blowupRay; split <;> decide
  · unfold blowupRay; split_ifs <;> simp; omega
  · simp [blowupRay]
  · rw [disc]
    simp [blowupRay, fun i : Fin a => i.isLt.ne]

lemma bound (hn : 1 ≤ n) (w : Fin (a+1) → ℤ) (hw : InSigma0 (a+1) n w)
    (hz : NonZeroVec w) :
    min (n : ℤ) (↑a+1) ≤ scaledLogDiscrep (a+1) n w := by
  rw [disc]
  have h := hw.1 (Fin.last a) rfl
  have g (i : Fin a) := hw.2 i.castSucc (Fin.last a) (Nat.succ_lt_succ i.isLt) rfl
  by_cases he : (n : ℤ) ≤ w (Fin.last a)
  · have s := Finset.sum_nonneg (s := Finset.univ) (fun i _ => g i)
    rw [Finset.sum_add_distrib] at s
    simp only [Int.ofNat_eq_natCast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    apply le_trans (min_le_left _ _)
    linarith
  have u (i : Fin a) : 0 ≤ w i.castSucc := by
    by_contra! e
    have := mul_le_mul_of_nonneg_left (show w i.castSucc ≤ -1 by omega)
      (Int.natCast_nonneg n)
    have := g i
    simp only [Int.ofNat_eq_natCast] at *
    linarith
  have v (i : Fin a) : 0 ≤ (n : ℤ) * w i.castSucc :=
    mul_nonneg (by positivity) (u i)
  by_cases e : w (Fin.last a) = 0
  · rw [e, mul_zero, add_zero]
    obtain ⟨k,hk⟩ := hz
    revert hk
    refine Fin.lastCases (by simp [e]) (fun i hi => ?_) k
    apply le_trans (min_le_left _ _)
    apply le_trans _ (Finset.single_le_sum (fun j _ => v j) (Finset.mem_univ i))
    exact le_mul_of_one_le_right (by positivity) (show 1 ≤ w i.castSucc by have := u i; omega)
  · apply le_trans (min_le_right _ _)
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => v i)
      (le_mul_of_one_le_right (by positivity) (by omega))

variable {R : Type}

abbrev ringOf (D : CharZeroDomain R) : CommRing R :=
  letI : Add R := ⟨D.add⟩
  letI : Mul R := ⟨D.mul⟩
  letI : Neg R := ⟨D.neg⟩
  letI : Zero R := ⟨D.zero⟩
  letI : One R := ⟨D.one⟩
  CommRing.ofMinimalAxioms D.add_assoc D.zero_add
    (fun x => (D.add_comm _ _).trans (D.add_neg x))
    D.mul_assoc D.mul_comm D.one_mul D.mul_add

lemma castEq [CommRing R] (k : ℕ) :
    domNatCast (0 : R) 1 (· + ·) k = ↑k := by
  induction k <;> simp_all [domNatCast]

lemma powEq [CommRing R] (x : R) (k : ℕ) :
    domPow 1 (· * ·) x k = x ^ k := by
  induction k <;> simp_all [domPow, pow_succ]

lemma sumEq [CommRing R] (d : ℕ) (f : Fin d → R) :
    domSumFin 0 (· + ·) d f = ∑ i, f i := by
  induction d with
  | zero => simp [domSumFin]
  | succ d ih => rw [domSumFin, ih, Fin.sum_univ_castSucc f]; rfl

lemma nd {A : Type} (L : List A) (h : NoDup L) : L.Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [NoDup] at h
    exact List.nodup_cons.mpr ⟨fun e => h.1 x e rfl, ih h.2⟩

open Polynomial in
lemma count [CommRing R] [IsDomain R] {d : ℕ} (hn : 0 < n)
    (b : Fin d → R) (hb : ∀ i, b i ≠ 0)
    (L : List (Fin d → R)) (h : NoDup L)
    (hs : ∀ x ∈ L, ∀ i, x i = 0 ∨ b i * x i ^ n + (d : R) = 0) :
    L.length ≤ (n+1)^d := by
  classical
  let p (i : Fin d) : R[X] := C (b i) * X^n + C (d : R)
  have deg (i) : (p i).natDegree = n := by
    unfold p; rw [natDegree_add_C, natDegree_C_mul (hb i), natDegree_X_pow]
  let s (i) := insert (0 : R) (p i).roots.toFinset
  have sub : L.toFinset ⊆ Fintype.piFinset s := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    rcases hs x (List.mem_toFinset.mp hx) i with e|e
    · exact Finset.mem_insert.mpr (.inl e)
    have nz : p i ≠ 0 := by
      intro ez
      have := deg i
      simp [ez, hn.ne] at this
    apply Finset.mem_insert.mpr
    right
    rw [Multiset.mem_toFinset, mem_roots nz]
    simpa [IsRoot, p] using e
  rw [← List.toFinset_card_of_nodup (nd L h)]
  apply (Finset.card_le_card sub).trans
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : Fin d, (n+1) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i _
      have hh := (p i).roots.toFinset_card_le.trans (card_roots' (p i))
      rw [deg] at hh
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hh 1)
    _ = _ := by simp

lemma integer : Nonempty (CharZeroDomain ℤ) := by
  refine ⟨⟨0, 1, (· + ·), Neg.neg, (· * ·), inferInstance, add_assoc, add_comm,
    zero_add, add_neg_cancel, mul_assoc, mul_comm, one_mul, mul_add,
    fun _ _ => mul_eq_zero.mp, ?_⟩⟩
  intro k hk
  rw [castEq]
  exact_mod_cast hk

end OMA.Aux_mo_94318

open OMA.S_mo_94318 OMA.Aux_mo_94318

theorem OMA.solution : type_of% @OMA.S_mo_94318.main := by
  refine ⟨?_, ?_, ?_, integer, ?_⟩
  · intro d n hd hn
    obtain _|a := d
    · omega
    refine ⟨?_, convex (by omega) hn, span, fun h => ⟨?_, ?_⟩⟩
    · intro k
      change (n : ℤ) * rayVec (a+1) n 0 k +
        sumFin (a+1) (fun j => rayVec (a+1) n j.succ k) = 0
      rw [rays, r0]
      simp [blowupRay, Fin.ext_iff]
      split <;> simp
    · exact fun k => (rays k).symm
    · rintro ⟨c,hc,e⟩
      specialize e (Fin.last a)
      rw [comb, if_pos rfl] at e
      change c 0 = 0 at hc
      simp only [hc, neg_zero, zero_add] at e
      have dv : (n : ℤ) ∣ 1 := ⟨c (Fin.last a).succ, by
        rw [mul_comm, e]; simp [blowupRay]⟩
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) dv
      omega
  · intro d n hd hn
    obtain _|a := d
    · omega
    have exc := exceptional (a+1) n hd
    refine ⟨fun w hw hz => ?_, exc, ?_⟩
    · have := bound hn w hw hz
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, min_def] at *
      constructor <;> split_ifs at * <;> omega
    · constructor
      · intro h
        have := h _ exc.1 exc.2.1
        rw [exc.2.2] at this
        simp only [Int.ofNat_eq_natCast] at this
        omega
      · intro h w hw hz
        have := bound hn w hw hz
        simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, min_def] at *
        split_ifs at * <;> omega
  · intro d n hd hn
    constructor
    · intro α m e
      unfold weightedDeg at e
      have h : m ≤ 1 := by
        by_contra! h
        have := Nat.mul_le_mul_left n (show 2 ≤ m by omega)
        omega
      interval_cases m <;> simp at e <;> omega
    · rw [(exceptional d n hd).2.2]
      omega
  · intro R D d n hd hn
    let : CommRing R := ringOf D
    have z : D.zero = (0 : R) := rfl
    have o : D.one = (1 : R) := rfl
    have ad : D.add = (· + ·) := rfl
    have mu : D.mul = (· * ·) := rfl
    have ng : D.neg = Neg.neg := rfl
    have nz (k : ℕ) (hk : k ≠ 0) : (k : R) ≠ 0 := by
      rw [← castEq]
      exact D.natCast_ne_zero k hk
    let : Nontrivial R := ⟨1, 0, by simpa using nz 1 one_ne_zero⟩
    let : NoZeroDivisors R := ⟨fun {_ _} => D.mul_eq_zero _ _⟩
    let : IsDomain R := NoZeroDivisors.to_isDomain R
    let b (i : Fin d) : R := ↑((d+n)*(i.val+1))
    have hb (i : Fin d) : b i ≠ 0 := nz _ (Nat.mul_ne_zero (by omega) (by omega))
    have ed : d-1 ≠ 0 := by omega
    have en : d+n-1 ≠ 0 := by omega
    have deriv (x : Fin d → R) (y : R) (j : Fin d) :
        partialX D d n x y j =
        (d : R) * y * x j ^ (d-1) + b j * x j ^ (d+n-1) := by
      simp only [partialX, z, o, ad, mu, castEq, powEq, b]
    refine ⟨?_, ?_, ?_, by omega, ?_⟩
    · intro x hx j
      have e := hx.2.2 j
      rw [deriv, z, mul_zero, zero_mul, zero_add] at e
      rw [z]
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left (hb j))
    · simp [IsAffineSing, antiCanF, fermatG, weightedH, deriv, z, o, ad, mu,
        powEq, sumEq, zero_pow (show d ≠ 0 by omega), zero_pow (show d+n ≠ 0 by omega),
        zero_pow ed, zero_pow en]
    · intro L hl hs
      apply OMA.Aux_mo_94318.count (by omega : 0 < n) b hb L hl
      intro x hx j
      have e := (hs x hx).2 j
      rw [deriv, o, z, mul_one, show d+n-1 = d-1+n by omega, pow_add] at e
      by_cases h : x j = 0
      · exact Or.inl h
      right
      apply (mul_eq_zero.mp (show x j ^ (d-1) * (b j * x j ^ n + (d : R)) = 0 by
        linear_combination e)).resolve_left (pow_ne_zero _ h)
    · intro _
      have two : (2 : R) ≠ 0 := by simpa using nz 2 (by decide)
      have three : (3 : R) ≠ 0 := by simpa using nz 3 (by decide)
      rcases neg_one_pow_eq_or R (3+n) with h|h <;>
        norm_num [fermatG, weightedH, domSumFin, witness3, z, o, ad, mu, ng,
          powEq, castEq, h, zero_pow (show 3+n ≠ 0 by omega)]
      all_goals grind
