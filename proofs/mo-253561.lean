import OMAStatements.S_mo_253561

open OMA.S_mo_253561

namespace OMA.P_mo_253561
open Filter
open scoped Topology

def A3 (p q : QCode) : ℕ := p.1 * q.1 + p.2.1 * q.2.1
def B3 (p q : QCode) : ℕ := p.1 * q.2.1 + p.2.1 * q.1
def kk (p q : QCode) : ℕ := (A3 p q - B3 p q) + (B3 p q - A3 p q)
def DD (p q : QCode) : ℕ := (p.2.2 + 1) * (q.2.2 + 1)
def code3 (p q : QCode) : QCode :=
  (kk p q * kk p q, 0, DD p q * DD p q - 1 + kk p q * kk p q)

lemma A3_prim : Primrec (fun t : QCode × QCode => A3 t.1 t.2) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))

lemma B3_prim : Primrec (fun t : QCode × QCode => B3 t.1 t.2) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd))

lemma kk_prim : Primrec (fun t : QCode × QCode => kk t.1 t.2) :=
  Primrec.nat_add.comp (Primrec.nat_sub.comp A3_prim B3_prim)
    (Primrec.nat_sub.comp B3_prim A3_prim)

lemma DD_prim : Primrec (fun t : QCode × QCode => DD t.1 t.2) :=
  Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1))
    (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 1))

lemma code3_prim : Primrec (fun t : QCode × QCode => code3 t.1 t.2) :=
  Primrec.pair (Primrec.nat_mul.comp kk_prim kk_prim)
    (Primrec.pair (Primrec.const 0)
      (Primrec.nat_add.comp
        (Primrec.nat_sub.comp (Primrec.nat_mul.comp DD_prim DD_prim) (Primrec.const 1))
        (Primrec.nat_mul.comp kk_prim kk_prim)))

lemma AB_cast (p q : QCode) : ((A3 p q : ℕ) : ℝ) - (B3 p q : ℕ) =
    ((p.1 : ℝ) - p.2.1) * ((q.1 : ℝ) - q.2.1) := by
  unfold A3 B3; push_cast; ring

lemma kk_sq (p q : QCode) : ((kk p q : ℕ) : ℝ) ^ 2 =
    (((p.1 : ℝ) - p.2.1) * ((q.1 : ℝ) - q.2.1)) ^ 2 := by
  rw [← AB_cast]
  unfold kk
  rcases le_total (A3 p q) (B3 p q) with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

lemma DD_cast (p q : QCode) : ((DD p q : ℕ) : ℝ) = ((p.2.2 : ℝ) + 1) * ((q.2.2 : ℝ) + 1) := by
  unfold DD; push_cast; ring

lemma value_code3 (p q : QCode) : value (code3 p q) =
    (value p * value q) ^ 2 / (1 + (value p * value q) ^ 2) := by
  have hD : 1 ≤ DD p q * DD p q := Nat.one_le_iff_ne_zero.2 (by unfold DD; positivity)
  have hden : ((DD p q * DD p q - 1 + kk p q * kk p q : ℕ) : ℝ) + 1 =
      ((DD p q : ℕ) : ℝ) ^ 2 + ((kk p q : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_add, Nat.cast_sub hD]; push_cast; ring
  have hnum : ((kk p q * kk p q : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = ((kk p q : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  unfold value code3
  simp only []
  rw [hnum, hden, kk_sq, DD_cast]
  have h1 : (0 : ℝ) < (p.2.2 : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (q.2.2 : ℝ) + 1 := by positivity
  set a : ℝ := (p.1 : ℝ) - p.2.1
  set b : ℝ := (q.1 : ℝ) - q.2.1
  have h3 : (0 : ℝ) < (((p.2.2 : ℝ) + 1) * ((q.2.2 : ℝ) + 1)) ^ 2 + (a * b) ^ 2 := by positivity
  have h4 : (0 : ℝ) < 1 + (a / ((p.2.2 : ℝ) + 1) * (b / ((q.2.2 : ℝ) + 1))) ^ 2 := by positivity
  field_simp

lemma phi_lip (t s : ℝ) : |t ^ 2 / (1 + t ^ 2) - s ^ 2 / (1 + s ^ 2)| ≤ |t - s| := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have e : t ^ 2 / (1 + t ^ 2) - s ^ 2 / (1 + s ^ 2) =
      (t - s) * (t + s) / ((1 + t ^ 2) * (1 + s ^ 2)) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos h1 h2), div_le_iff₀ (mul_pos h1 h2)]
  have : |t + s| ≤ (1 + t ^ 2) * (1 + s ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (s - 1), sq_nonneg (t + 1),
      sq_nonneg (s + 1), mul_nonneg (sq_nonneg t) (sq_nonneg s)]
  exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

lemma err_pos (n : ℕ) : 0 < err n := by unfold err; positivity

lemma abs_value_le (q : QCode) : |value q| ≤ ((q.1 + q.2.1 : ℕ) : ℝ) := by
  unfold value
  have h1 : (1 : ℝ) ≤ (q.2.2 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) q.2.2; linarith
  rw [abs_div, abs_of_pos (show (0 : ℝ) < (q.2.2 : ℝ) + 1 by linarith),
    div_le_iff₀ (show (0 : ℝ) < (q.2.2 : ℝ) + 1 by linarith)]
  have ha := Nat.cast_nonneg (α := ℝ) q.1
  have hb := Nat.cast_nonneg (α := ℝ) q.2.1
  have : |(q.1 : ℝ) - q.2.1| ≤ (q.1 : ℝ) + q.2.1 := by
    rw [abs_le]; constructor <;> linarith
  push_cast
  nlinarith [mul_nonneg (add_nonneg ha hb) (Nat.cast_nonneg (α := ℝ) q.2.2)]

end OMA.P_mo_253561

open Filter
open scoped Topology

open OMA.P_mo_253561 in
theorem OMA.solution : type_of% @OMA.S_mo_253561.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Cauchy criterion
    intro f x
    constructor
    · rintro ⟨L, hL⟩ ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hL.cauchySeq ε hε
      exact ⟨N, fun y z hy hz => hN y hy z hz⟩
    · intro h
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
      obtain ⟨Y, hY⟩ := h ε hε
      exact ⟨Y, fun m hm n hn => hY m n hm hn⟩
  · -- f x y = y
    refine ⟨fun _ y => y, ⟨⟨fun t => t.2.1, Computable.fst.comp Computable.snd, ?_⟩,
      ⟨fun t => t.2, Computable.snd, ?_⟩⟩, ?_⟩
    · intro p q n
      rw [dist_self]; exact (err_pos n).le
    · intro R n x x' y y' _ _ _ _ _ h
      exact h
    · intro x L
      exact not_tendsto_nhds_of_tendsto_atTop tendsto_id L
  · -- discontinuous pointwise limit
    refine ⟨fun x y => (x * y) ^ 2 / (1 + (x * y) ^ 2), fun x => if x = 0 then 0 else 1,
      ⟨⟨fun t => code3 t.1 t.2.1, ?_, ?_⟩, ⟨fun t => 2 * t.1 * (t.2 + 1), ?_, ?_⟩⟩, ?_, ?_⟩
    · exact (code3_prim.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))).to_comp
    · intro p q n
      show dist (value (code3 p q)) _ ≤ _
      rw [value_code3, dist_self]; exact (err_pos n).le
    · exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))).to_comp
    · intro R n x x' y y' hx hx' hy hy' hdx hdy
      show dist ((x * y) ^ 2 / (1 + (x * y) ^ 2)) ((x' * y') ^ 2 / (1 + (x' * y') ^ 2)) ≤ err n
      rw [Real.dist_eq] at hdx hdy ⊢
      refine (phi_lip _ _).trans ?_
      have e : x * y - x' * y' = x * (y - y') + y' * (x - x') := by ring
      have hm : |x * y - x' * y'| ≤ 2 * R * err (2 * R * (n + 1)) := by
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        have := abs_nonneg (y - y')
        have := abs_nonneg (x - x')
        nlinarith [mul_le_mul hx hdy (abs_nonneg _) hR, mul_le_mul hy' hdx (abs_nonneg _) hR]
      refine hm.trans ?_
      unfold err
      push_cast
      have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · intro x
      beta_reduce
      by_cases hx : x = 0
      · subst hx
        simp only [zero_mul, if_true]
        have : (fun y : ℝ => (0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2)) = fun _ => 0 := by
          funext y; simp
        rw [this]; exact tendsto_const_nhds
      · rw [if_neg hx]
        have hx2 : (0 : ℝ) < x ^ 2 := by positivity
        have h1 : Tendsto (fun y : ℝ => x ^ 2 * y ^ 2) atTop atTop :=
          (tendsto_pow_atTop two_ne_zero).const_mul_atTop hx2
        have h2 : Tendsto (fun y : ℝ => (1 + x ^ 2 * y ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 h1)
        have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
        rw [sub_zero] at h3
        refine h3.congr fun y => ?_
        have hp : (0 : ℝ) < 1 + x ^ 2 * y ^ 2 := by positivity
        rw [mul_pow]
        field_simp
        ring
    · rintro ⟨_, m, _, hm⟩
      have he := err_pos (m (1, 1))
      have hle : err (m (1, 1)) ≤ 1 := by
        unfold err; rw [div_le_one (by positivity)]
        have := Nat.cast_nonneg (α := ℝ) (m (1, 1)); linarith
      have := hm 1 1 0 (err (m (1, 1))) (by simp) (by rw [abs_of_pos he]; simpa using hle)
        (by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos he])
      beta_reduce at this
      rw [if_pos rfl, if_neg he.ne', Real.dist_eq] at this
      unfold err at this
      norm_num at this
  · -- effective uniform convergence implies computability
    rintro f g ⟨⟨af, haf, haf'⟩, ⟨mf, hmf, hmf'⟩⟩ hlim ⟨T, hTc, hT'⟩
    have pR : Primrec (fun t : QCode × ℕ => t.1.1 + t.1.2.1) :=
      Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have pk : Primrec (fun t : QCode × ℕ => 2 * t.2 + 1) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1)
    have pk3 : Primrec (fun t : ℕ × ℕ => 3 * t.2 + 2) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd) (Primrec.const 2)
    refine ⟨⟨fun t => af (t.1, (T (t.1.1 + t.1.2.1, 2 * t.2 + 1), 0, 0), 2 * t.2 + 1), ?_, ?_⟩,
      ⟨fun t => mf (t.1 + T (t.1, 3 * t.2 + 2), 3 * t.2 + 2), ?_, ?_⟩⟩
    · have hT1 : Computable (fun t : QCode × ℕ => T (t.1.1 + t.1.2.1, 2 * t.2 + 1)) :=
        hTc.comp (Computable.pair pR.to_comp pk.to_comp)
      exact haf.comp (Computable.pair Computable.fst
        (Computable.pair (Computable.pair hT1 (Computable.const 0)) pk.to_comp))
    · intro q n
      set R := q.1 + q.2.1
      set k := 2 * n + 1
      have hv : value ((T (R, k), 0, 0) : QCode) = (T (R, k) : ℝ) := by
        unfold value; simp
      have h1 := haf' q (T (R, k), 0, 0) k
      rw [hv] at h1
      have h2 := hT' R k (value q) (T (R, k) : ℝ) (abs_value_le q) le_rfl
      have he : err k + err k = err n := by
        unfold err; simp only [k]; push_cast; field_simp; ring
      calc dist (value (af (q, (T (R, k), 0, 0), k))) (g (value q))
          ≤ dist (value (af (q, (T (R, k), 0, 0), k))) (f (value q) (T (R, k) : ℝ))
            + dist (f (value q) (T (R, k) : ℝ)) (g (value q)) := dist_triangle _ _ _
        _ ≤ err k + err k := add_le_add h1 h2
        _ = err n := he
    · have hTm : Computable (fun t : ℕ × ℕ => T (t.1, 3 * t.2 + 2)) :=
        hTc.comp (Computable.pair Computable.fst pk3.to_comp)
      have hR' : Computable (fun t : ℕ × ℕ => t.1 + T (t.1, 3 * t.2 + 2)) :=
        Primrec.nat_add.to_comp.comp Computable.fst hTm
      exact hmf.comp (Computable.pair hR' pk3.to_comp)
    · intro R n x x' hx hx' hd
      set k := 3 * n + 2
      set y : ℝ := (T (R, k) : ℝ)
      have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
      have hRT : ((R + T (R, k) : ℕ) : ℝ) = (R : ℝ) + y := by push_cast; rfl
      have h1 := hT' R k x y hx le_rfl
      have h2 := hT' R k x' y hx' le_rfl
      have h3 := hmf' (R + T (R, k)) k x x' y y (by rw [hRT]; linarith) (by rw [hRT]; linarith)
        (by rw [hRT, abs_of_nonneg hy0]; have := Nat.cast_nonneg (α := ℝ) R; linarith)
        (by rw [hRT, abs_of_nonneg hy0]; have := Nat.cast_nonneg (α := ℝ) R; linarith)
        hd (by rw [dist_self]; exact (err_pos _).le)
      have he : err k + err k + err k = err n := by
        unfold err; simp only [k]; push_cast; field_simp; ring
      calc dist (g x) (g x') ≤ dist (g x) (f x y) + dist (f x y) (f x' y) + dist (f x' y) (g x') :=
            dist_triangle4 _ _ _ _
        _ ≤ err k + err k + err k := by
            rw [dist_comm (g x)]; exact add_le_add (add_le_add h1 h3) h2
        _ = err n := he
