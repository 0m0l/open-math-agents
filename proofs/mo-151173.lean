import OMAStatements.S_mo_151173

/-!
A finite obstruction for nine signed partition series.
Credit: @Zac0dev

Normalize the first coefficient by substituting -X if necessary. Keep only
the first series and the product, whose support is prescribed modulo two.
The logarithmic derivative of their ratio vanishes at indices coprime
to 210. A Taylor expansion through order two turns these identities into
bounded linear systems for each remaining choice of coefficients.
All cuts below are verified by integer arithmetic in the kernel.
-/

/-! Parity of the signed partition product in MathOverflow 151173.
The initial shift by nine is omitted until the final theorem. -/
namespace PartitionNine
open Polynomial
noncomputable section
abbrev F := ZMod 2
abbrev R := Polynomial F
abbrev S := PowerSeries F

def D (k : ℕ) : R := 1 - X ^ k
def Q : R := ∏ k ∈ Finset.Icc 1 9, D k

def signedFactor (k : ℕ) (e : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if k ∣ m then e (m / k) else 0

def product (ε : ℕ → ℕ → ℤ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.Icc 1 9, signedFactor k (ε k)

def red : PowerSeries ℤ →+* S := PowerSeries.map (Int.castRingHom F)

lemma inverse_factor {k : ℕ} (hk : 1 ≤ k) (e : ℕ → ℤ)
    (he : ∀ j, e j = 1 ∨ e j = -1) :
    red (signedFactor k e) * (D k : S) = 1 := by
  have hc (i : ℕ) : PowerSeries.coeff i (red (signedFactor k e)) = if k ∣ i then 1 else 0 := by
    rw [red,signedFactor,PowerSeries.coeff_map,PowerSeries.coeff_mk]
    split
    · rcases he (i / k) with h|h <;> rw [h] <;> simp
    · simp
  ext n
  rw [D,coe_sub,coe_one,coe_pow,coe_X,mul_sub,mul_one,map_sub,
    PowerSeries.coeff_mul_X_pow',hc,hc,PowerSeries.coeff_one]
  by_cases h : k ≤ n
  · simp only [if_pos h,Nat.dvd_sub_iff_left h (dvd_refl k), sub_self,if_neg (by omega : n ≠ 0)]
  · rw [if_neg h,sub_zero]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg (fun hd => h (Nat.le_of_dvd (by omega) hd)), if_neg hn]

theorem inverse {ε : ℕ → ℕ → ℤ} (he : ∀ k j, ε k j = 1 ∨ ε k j = -1) :
    red (product ε) * (Q : S) = 1 := by
  rw [product,Q,← Polynomial.coeToPowerSeries.ringHom_apply,map_prod,map_prod,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k hk => inverse_factor (Finset.mem_Icc.mp hk).1 (ε k) (he k)

def seq (ε : ℕ → ℕ → ℤ) (n : ℕ) : ℤ :=
  PowerSeries.coeff n (PowerSeries.X ^ 9 * product ε)

end
end PartitionNine

namespace PartitionNine
open PowerSeries
noncomputable section

abbrev Series := PowerSeries ℤ

def pairing (m : ℕ) (w : ℕ → ℤ) (f : Series) : ℤ :=
  ∑ j ∈ Finset.range m, w j * coeff j f

def col (m : ℕ) (w : ℕ → ℤ) (f : Series) (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, if r ≤ j then w j * coeff (j - r) f else 0

lemma pairing_mul (m : ℕ) (w : ℕ → ℤ) (f g : Series) :
    pairing m w (f*g) = ∑ r ∈ Finset.range m, coeff r f * col m w g r := by
  unfold pairing col
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun r j =>
    coeff r f * (if r ≤ j then w j * coeff (j-r) g else 0))]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a f * coeff b g), Finset.mul_sum]
  have hsub : Finset.range (j+1) ⊆ Finset.range m :=
    Finset.range_mono (Finset.mem_range.mp hj)
  refine Eq.trans ?_ (Finset.sum_subset hsub (f := fun r =>
    coeff r f * if r ≤ j then w j * coeff (j-r) g else 0) ?_)
  · refine Finset.sum_congr rfl ?_
    intro r hr
    have le : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    simp only [le, if_true]
    ring
  · intro r _ hr
    simp only [Finset.mem_range] at hr
    rw [if_neg (by omega : ¬ r ≤ j), mul_zero]

lemma pairing_le {m : ℕ} {w b : ℕ → ℤ} {f : Series}
    (h : ∀ i < m, |coeff i f| ≤ b i) :
    |pairing m w f| ≤ ∑ i ∈ Finset.range m, |w i| * b i := by
  unfold pairing
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i (Finset.mem_range.mp hi)) (abs_nonneg _)

lemma pairing_mul_le {m : ℕ} {w b : ℕ → ℤ} {f g : Series}
    (h : ∀ i < m, |coeff i f| ≤ b i) :
    |pairing m w (f*g)| ≤ ∑ i ∈ Finset.range m, b i * |col m w g i| := by
  rw [pairing_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i (Finset.mem_range.mp hi)) (abs_nonneg _)

end
end PartitionNine

namespace PartitionNine
open PowerSeries
noncomputable section

def unsigned : Series := product (fun _ _ => 1)

def parityBound (i : ℕ) : ℤ := if 2 ∣ coeff i unsigned then 0 else 1

theorem support_bound {ε : ℕ → ℕ → ℤ} (he : ∀ k j, ε k j = 1 ∨ ε k j = -1)
    (hb : ∀ n, seq ε n ∈ ({-1,0,1} : Set ℤ)) (i : ℕ) :
    |coeff i (product ε)| ≤ parityBound i := by
  have hflat := hb (i+9)
  rw [seq, coeff_X_pow_mul] at hflat
  have redsame : red (product ε) = red unsigned := by
    have hr : red unsigned * (Q : S) = 1 := inverse (ε := fun _ _ => 1) (fun _ _ => Or.inl rfl)
    calc
      _ = red (product ε) * (red unsigned * (Q : S)) := by rw [hr, mul_one]
      _ = red unsigned * (red (product ε) * (Q : S)) := by ring
      _ = red unsigned := by rw [inverse he, mul_one]
  have hc : ((coeff i (product ε) : ℤ) : ZMod 2) = (coeff i unsigned : ℤ) := by
    have := congrArg (coeff i) redsame
    simpa only [red, coeff_map, Int.coe_castRingHom] using this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hflat
  unfold parityBound
  split
  · rename_i h
    have hu : ((coeff i unsigned : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h)
    rw [hu] at hc
    rcases hflat with e | e | e
    · rw [e] at hc
      exact False.elim ((by decide : ((-1 : ℤ) : ZMod 2) ≠ 0) hc)
    · simp [e]
    · rw [e] at hc
      exact False.elim ((by decide : ((1 : ℤ) : ZMod 2) ≠ 0) hc)
  · rcases hflat with h|h|h <;> rw [h] <;> norm_num

end
end PartitionNine

/-!
Exact coefficient extraction by evaluation at a large even integer.
The inequalities justify centered rounding for negative coefficients too.
-/
namespace PartitionNine
open Finset Polynomial

def radix : ℤ := 2^96
def half : ℤ := 2^95

def atPlace (x : ℤ) (i : ℕ) : ℤ :=
  (((2*x + radix^i) / (2 * radix^i)) + half) % radix - half

theorem radix_pos : 0 < radix := by decide

noncomputable section

def low (p : ℤ[X]) (n : ℕ) : ℤ := ∑ i ∈ range n, p.coeff i * radix^i

lemma split_eval (p : ℤ[X]) (n : ℕ) :
    ∃ z : ℤ, p.eval radix = low p n + radix^n * z := by
  refine ⟨∑ i ∈ range (p.natDegree + 1), p.coeff (n+i) * radix^i, ?_⟩
  rw [eval_eq_sum_range' (show p.natDegree < n + (p.natDegree+1) by omega),
      sum_range_add, Finset.mul_sum]
  unfold low
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring

lemma range_low (p : ℤ[X]) (n : ℕ)
    (h : ∀ i < n, 2 * |p.coeff i| < radix) :
    |2 * low p n| < radix^n := by
  induction n with
  | zero => simp [low]
  | succ n ih =>
    have hr : 0 < radix^n := pow_pos radix_pos _
    have hi := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    have hs : 2 * |p.coeff n| + 1 ≤ radix := by omega
    rw [show low p (n+1) = low p n + p.coeff n * radix^n by rw [low,low,sum_range_succ],
      mul_add]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul (2 : ℤ) (p.coeff n * radix^n), abs_of_pos (by decide : (0:ℤ) < 2),
        abs_mul (p.coeff n) (radix^n), abs_of_pos hr, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hs hr.le]

theorem extract (p : ℤ[X]) (n : ℕ)
    (h : ∀ i ≤ n, 2 * |p.coeff i| < radix) :
    atPlace (p.eval radix) n = p.coeff n := by
  obtain ⟨z,hz⟩ := split_eval p (n+1)
  rw [show low p (n+1) = low p n + p.coeff n * radix^n by rw [low,low,sum_range_succ],
    pow_succ] at hz
  have hl := abs_lt.mp (range_low p n (fun i hi => h i hi.le))
  have hh := h n le_rfl
  have hr := abs_le.mp (show |p.coeff n| ≤ half - 1 by
    have := (show radix = 2 * half by decide)
    omega)
  have rb : radix = 2 * half := by decide
  have hp : 0 < radix^n := pow_pos radix_pos _
  have eq : 2*p.eval radix + radix^n = (2*low p n + radix^n) +
      (2*radix^n) * (p.coeff n + radix*z) := by rw [hz]; ring
  unfold atPlace
  rw [eq, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add, add_right_comm, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega), add_sub_cancel_right]

/-- A certificate for the first m coefficients of f encoded in one integer. -/
def Packed (m : ℕ) (f : Series) (v size : ℤ) : Prop :=
  0 ≤ size ∧ (∀ i < m, |PowerSeries.coeff i f| ≤ size) ∧
    ∃ p : ℤ[X], p.eval radix = v ∧ ∀ i < m, p.coeff i = PowerSeries.coeff i f

lemma Packed.read {m : ℕ} {f : Series} {v a : ℤ} (hp : Packed m f v a)
    (ha : 2*a < radix) {i : ℕ} (hi : i < m) :
    atPlace v i = PowerSeries.coeff i f := by
  obtain ⟨_,hbound,p,rfl,he⟩ := hp
  rw [extract p i, he i hi]
  intro j hj
  rw [he j (by omega)]
  exact lt_of_le_of_lt (by gcongr; exact hbound j (by omega)) ha

lemma Packed.of_formula {m : ℕ} (hm : 0 < m) {f : Series} (F : ℕ → ℤ)
    (hf : ∀ i < m, PowerSeries.coeff i f = F i)
    {a : ℤ} (ha : 0 ≤ a) (hbound : ∀ i < m, |F i| ≤ a) :
    Packed m f (∑ i ∈ range m, F i * radix^i) a := by
  refine ⟨ha, fun i hi => (hf i hi).symm ▸ hbound i hi, PowerSeries.trunc m f, ?_, ?_⟩
  · have ht : (PowerSeries.trunc m f).natDegree < m := by
      cases m with
      | zero => omega
      | succ n => exact PowerSeries.natDegree_trunc_lt f n
    rw [eval_eq_sum_range' ht]
    apply Finset.sum_congr rfl
    intro i hi
    rw [PowerSeries.coeff_trunc, if_pos (mem_range.mp hi), hf i (mem_range.mp hi)]
  · intro i hi
    rw [PowerSeries.coeff_trunc, if_pos hi]

lemma Packed.one (m : ℕ) : Packed m 1 1 1 := by
  refine ⟨by decide, ?_, 1, by simp, ?_⟩
  · intro i _
    rw [PowerSeries.coeff_one]
    split <;> simp
  · intro i _
    simp [coeff_one, PowerSeries.coeff_one]

lemma Packed.mul {m : ℕ} {f g : Series} {x y a b : ℤ}
    (h : Packed m f x a) (k : Packed m g y b) :
    Packed m (f*g) (x*y) ((m:ℤ)*a*b) := by
  rcases h with ⟨ha,hf,p,hx,hp⟩
  rcases k with ⟨hb,hg,q,hy,hq⟩
  refine ⟨by positivity, ?_, p*q, by rw [eval_mul,hx,hy], ?_⟩
  · intro i hi
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans (b := ∑ _j ∈ range (i+1), a*b)
    · apply Finset.sum_le_sum
      intro j hj
      have := mem_range.mp hj
      simp only [abs_mul]
      exact mul_le_mul (hf j (by omega)) (hg (i-j) (by omega)) (abs_nonneg _) ha
    · rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  · intro i hi
    rw [← coeff_coe, Polynomial.coe_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨j,l⟩ hj
    have he : j+l=i := by simpa using hj
    simp only [coeff_coe]
    rw [hp j (by omega), hq l (by omega)]

end
end PartitionNine

namespace PartitionNine
open Finset PowerSeries

def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => isum f i + f i

def iprod (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | i+1 => iprod f i * f (i+1)

lemma isum_eq (f : ℕ → ℤ) (n : ℕ) : isum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum, ih, sum_range_succ]

lemma iprod_eq (f : ℕ → ℤ) (n : ℕ) : iprod f n = ∏ i ∈ Icc 1 n, f i := by
  induction n with
  | zero => simp [iprod]
  | succ n ih => rw [iprod, ih, prod_Icc_succ_top (by omega)]

def writeCode (m : ℕ) (F : ℕ → ℤ) := isum (fun i => F i * radix^i) m

def onesCode (m : ℕ) : ℤ :=
  iprod (fun k => writeCode m (fun i => if k ∣ i then 1 else 0)) 9

noncomputable section

lemma Packed.write {m : ℕ} (hm : 0 < m) {f : Series} (F : ℕ → ℤ)
    (hf : ∀ i < m, coeff i f = F i) {a : ℤ} (ha : 0 ≤ a)
    (hbound : ∀ i < m, |F i| ≤ a) : Packed m f (writeCode m F) a := by
  rw [writeCode, isum_eq]
  exact Packed.of_formula hm F hf ha hbound

lemma Packed.product {m : ℕ} {v : ℕ → Series} {x : ℕ → ℤ}
    (h : ∀ i, Packed m (v i) (x i) 1) (n : ℕ) :
    Packed m (∏ k ∈ Icc 1 n, v k) (iprod x n) ((m:ℤ)^n) := by
  induction n with
  | zero => simpa [iprod] using Packed.one m
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega), iprod, pow_succ']
    simpa only [mul_one] using ih.mul (h (n+1))

lemma ones_ok (m : ℕ) (hm : 0 < m) :
    Packed m unsigned (onesCode m) ((m:ℤ)^9) := by
  apply Packed.product (v := fun k => signedFactor k (fun _ => 1))
  intro k
  apply Packed.write hm
  · intro i _
    simp [signedFactor]
  · decide
  · intro i _
    split <;> simp

end
end PartitionNine

/-!
Use the logarithmic derivative to project the nine series onto the first
factor and their product. All operations are over the integers.
-/

namespace PartitionNine.PF
open PowerSeries Finset
noncomputable section

def euler (a : Series) : Series := X * derivative ℤ a
def recip (a : Series) : Series := invOfUnit a 1
def ld (a : Series) : Series := euler a * recip a

lemma euler_coeff (a : Series) (n : ℕ) :
    coeff n (euler a) = n * coeff n a := by
  cases n with
  | zero => simp [euler]
  | succ n =>
    rw [euler, ← pow_one (X : Series), coeff_X_pow_mul, coeff_derivative]
    push_cast
    ring

lemma euler_mul (a b : Series) :
    euler (a*b) = euler a*b + a*euler b := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

lemma mul_recip {a : Series} (ha : constantCoeff a = 1) : a * recip a = 1 :=
  mul_invOfUnit a 1 ha

lemma ld_mul_self {a : Series} (ha : constantCoeff a = 1) :
    ld a * a = euler a := by
  rw [ld,mul_assoc,mul_comm (recip a),mul_recip ha,mul_one]

lemma ld_unique {a b : Series} (ha : constantCoeff a = 1) (h : b*a = euler a) :
    ld a = b := by
  rw [ld, ← h, mul_assoc, mul_recip ha, mul_one]

lemma ld_mul {a b : Series} (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    ld (a*b) = ld a + ld b := by
  apply ld_unique (by rw [map_mul,ha,hb,one_mul])
  rw [euler_mul, ← ld_mul_self ha, ← ld_mul_self hb]
  ring

lemma ld_prod (s : Finset ℕ) (a : ℕ → Series) (ha : ∀ i, constantCoeff (a i) = 1) :
    ld (∏ i ∈ s, a i) = ∑ i ∈ s, ld (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [ld,euler]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,ld_mul (ha i) (by simp [map_prod,ha]),ih]

lemma ld_expand {a : Series} (ha : constantCoeff a = 1) (k : ℕ) (hk : k ≠ 0) :
    ld (expand k hk a) = C (k : ℤ) * expand k hk (ld a) := by
  apply ld_unique (by simp [ha])
  rw [mul_assoc,← map_mul,ld_mul_self ha]
  ext n
  rw [coeff_C_mul,euler_coeff,coeff_expand,coeff_expand]
  split
  · rename_i h
    rw [euler_coeff,←mul_assoc,← Nat.cast_mul,Nat.mul_div_cancel' h]
  · simp

lemma signed_eq (k : ℕ) (hk : k ≠ 0) (e : ℕ → ℤ) :
    signedFactor k e = expand k hk (mk e) := by
  ext n
  rw [signedFactor,coeff_mk,coeff_expand,coeff_mk]

lemma const_signed (k : ℕ) {e : ℕ → ℤ} (he : e 0 = 1) :
    constantCoeff (signedFactor k e) = 1 := by
  simp [signedFactor,he]

lemma coeff_one_ld {a : Series} (ha : constantCoeff a = 1) :
    coeff 1 (ld a) = coeff 1 a := by
  have h := congrArg (coeff 1) (ld_mul_self ha)
  have h0 : coeff 0 (ld a) = 0 := by simp [ld,euler]
  rw [euler_coeff,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (ld a) * coeff j a)] at h
  simpa [sum_range_succ,h0,ha] using h

lemma euler_divisible {a : Series} {t : ℕ} (h : X ^ t ∣ a) : X ^ t ∣ euler a := by
  rw [X_pow_dvd_iff] at *
  intro i hi
  rw [euler_coeff,h i hi,mul_zero]

theorem linear_ld {a b : Series} (hb : constantCoeff b = 1) {d : ℕ}
    (h : ∀ i ≤ d, coeff i a = coeff i b)
    {n : ℕ} (hn : n ≤ 2*d+1) :
    coeff n (ld a) =
      coeff n (ld b) + n * coeff n ((a-b) * recip b) := by
  let u := (a-b)*recip b
  have hd : X ^ (d+1) ∣ u := by
    apply dvd_mul_of_dvd_left
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,h i (by omega),sub_self]
  have h0 : constantCoeff u = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    exact (X_pow_dvd_iff.mp hd) 0 (by omega)
  have hc : constantCoeff (1+u) = 1 := by simp [h0]
  have hfac : a = b * (1 + u) := by
    unfold u
    rw [mul_add, mul_one, mul_left_comm b, mul_recip hb, mul_one]
    ring
  have eq : ld (1+u) * (1+u) = euler u := by
    rw [ld_mul_self hc]
    simp [euler]
  have hl : X ^ (d+1) ∣ ld (1+u) := by
    rw [ld, show euler (1+u) = euler u by simp [euler]]
    exact dvd_mul_of_dvd_left (euler_divisible hd) _
  have hz := mul_dvd_mul hl hd
  rw [←pow_add, X_pow_dvd_iff] at hz
  have he := congrArg (coeff n) eq
  rw [mul_add,mul_one,map_add,hz n (by omega),add_zero,euler_coeff] at he
  conv_lhs => rw [hfac,ld_mul hb hc,map_add,he]

end
end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset
noncomputable section

lemma recurrence {a : Series} (ha : constantCoeff a = 1) (n : ℕ) :
    coeff n (ld a) = n * coeff n a -
      ∑ i ∈ range n, coeff i (ld a) * coeff (n-i) a := by
  have h := congrArg (coeff n) (ld_mul_self ha)
  rw [euler_coeff,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (ld a) * coeff j a),sum_range_succ,Nat.sub_self,
    coeff_zero_eq_constantCoeff,ha,mul_one] at h
  linear_combination h

lemma two_sum (n : ℕ) :
    (∑ i ∈ range n, ((2:ℤ)^i - 1)) = 2^n - 1 - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    ring

theorem ld_bound {a : Series} (ha : constantCoeff a = 1)
    (hb : ∀ i, |coeff i a| ≤ 1) (n : ℕ) :
    |coeff n (ld a)| ≤ 2^n - 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [recurrence ha]
    refine (abs_sub _ _).trans ?_
    have h1 : |(n : ℤ) * coeff n a| ≤ n := by
      rw [abs_mul,Int.abs_natCast]
      simpa using mul_le_mul_of_nonneg_left (hb n) (Int.natCast_nonneg n)
    have h2 : |∑ i ∈ range n, coeff i (ld a)*coeff (n-i) a| ≤ (2:ℤ)^n-1-n := by
      rw [← two_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro i hi
      rw [abs_mul]
      apply le_trans _ (ih i (mem_range.mp hi))
      simpa using mul_le_mul_of_nonneg_left (hb (n-i)) (abs_nonneg (coeff i (ld a)))
    omega

def partBound (n k : ℕ) : ℤ := if k ∣ n then k * ((2:ℤ)^(n/k) - 1) else 0
def radius (n : ℕ) : ℤ := ∑ k ∈ Icc 2 9, partBound n k

lemma row_coeff (e : ℕ → ℤ) (h0 : e 0 = 1) {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    coeff n (ld (signedFactor k e)) =
    if k ∣ n then k * coeff (n/k) (ld (mk e)) else 0 := by
  have h : constantCoeff (mk e) = 1 := by simpa [←coeff_zero_eq_constantCoeff] using h0
  rw [signed_eq k hk,ld_expand h,coeff_C_mul,coeff_expand]
  split <;> simp

lemma row_bound (e : ℕ → ℤ) (he : ∀ j, e j = 1 ∨ e j = -1) (h0 : e 0 = 1)
    {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    |coeff n (ld (signedFactor k e))| ≤ partBound n k := by
  have h : constantCoeff (mk e) = 1 := by simpa [←coeff_zero_eq_constantCoeff] using h0
  have hf (i : ℕ) : |coeff i (mk e)| ≤ 1 := by
    rw [coeff_mk]
    rcases he i with h|h <;> simp [h]
  rw [row_coeff e h0 hk,partBound]
  split
  · rw [abs_mul,Int.abs_natCast]
    exact mul_le_mul_of_nonneg_left (ld_bound h hf _) (Int.natCast_nonneg k)
  · simp

lemma projection (ε : ℕ → ℕ → ℤ) (h0 : ∀ k, ε k 0 = 1) :
    ld (product ε) - ld (mk (ε 1)) = ∑ k ∈ Icc 2 9, ld (signedFactor k (ε k)) := by
  have I : Icc 1 9 = insert 1 (Icc 2 9 : Finset ℕ) := by decide
  have hf : signedFactor 1 (ε 1) = mk (ε 1) := by
    ext i
    simp [signedFactor]
  rw [product,ld_prod _ _ (fun k => const_signed k (h0 k)),I,
    sum_insert (by decide : 1 ∉ (Icc 2 9 : Finset ℕ)),hf,add_sub_cancel_left]

theorem log_constraint {ε : ℕ → ℕ → ℤ} (he : ∀ k j, ε k j = 1 ∨ ε k j = -1)
    (h0 : ∀ k, ε k 0 = 1) (n : ℕ) :
    |coeff n (ld (product ε) - ld (mk (ε 1)))| ≤ radius n := by
  rw [projection ε h0,map_sum,radius]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro k hk
  exact row_bound _ (he k) (h0 k) (by have := (mem_Icc.mp hk).1; omega) n

end
end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset
noncomputable section

def keep (d : ℕ) (a : Series) : Series := mk fun i => if i ≤ d then coeff i a else 0
def tailCost (m d : ℕ) (b w : ℕ → ℤ) (a : Series) : ℤ :=
  ∑ i ∈ range m, (if i ≤ d then 0 else b i) * |col m (fun j => w j*j) (recip a) i|

lemma keep_coeff (d : ℕ) (a : Series) (i : ℕ) :
    coeff i (keep d a) = if i ≤ d then coeff i a else 0 := coeff_mk _ _

lemma keep_const (d : ℕ) {a : Series} (ha : constantCoeff a = 1) :
    constantCoeff (keep d a) = 1 := by
  rw [←coeff_zero_eq_constantCoeff,keep_coeff, if_pos (Nat.zero_le _),
    coeff_zero_eq_constantCoeff,ha]

lemma weighted_ld {m d : ℕ} (hm : m ≤ 2*d+2) {a : Series} (ha : constantCoeff a = 1)
    (w : ℕ → ℤ) :
    pairing m w (ld a) = pairing m w (ld (keep d a)) +
      pairing m (fun i => w i*i) ((a-keep d a)*recip (keep d a)) := by
  unfold pairing
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [linear_ld (keep_const d ha)
    (fun j hj => (show coeff j a = coeff j (keep d a) by rw [keep_coeff,if_pos hj]))
    (by omega : i ≤ 2*d+1)]
  ring

lemma keep_le {m d : ℕ} {b : ℕ → ℤ} {a : Series} (hb : ∀ i, |coeff i a| ≤ b i)
    (w : ℕ → ℤ) :
    |pairing m (fun i => w i*i) ((a-keep d a)*recip (keep d a))| ≤
      tailCost m d b w (keep d a) := by
  apply pairing_mul_le
  intro i _
  rw [map_sub,keep_coeff]
  split
  · simp
  · simpa using hb i

lemma pairing_sub (m : ℕ) (w : ℕ → ℤ) (a b : Series) :
    pairing m w (a-b) = pairing m w a - pairing m w b := by
  simp only [pairing,map_sub,mul_sub,sum_sub_distrib]

end
end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset
noncomputable section

lemma small_prime {ε : ℕ → ℕ → ℤ} (he : ∀ k j, ε k j = 1 ∨ ε k j = -1)
    (h0 : ∀ k, ε k 0 = 1) {n : ℕ} (hn : n ∈ ({2,3,5,7} : Finset ℕ)) :
    |coeff n (ld (product ε) - ld (mk (ε 1)))| = n := by
  have keys : n ∈ Icc 2 9 ∧ n.Prime := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with (rfl|rfl|rfl|rfl) <;> decide
  rw [projection ε h0,map_sum,Finset.sum_eq_single_of_mem n keys.1]
  · have h : constantCoeff (mk (ε n)) = 1 := by
      simpa [←coeff_zero_eq_constantCoeff] using h0 n
    rw [row_coeff _ (h0 n) keys.2.ne_zero,if_pos (dvd_refl n),
      Nat.div_self keys.2.pos,coeff_one_ld h,coeff_mk]
    rcases he n 1 with e|e <;> simp [e]
  · intro k hk hne
    have g := (mem_Icc.mp hk).1
    have h : ¬ k ∣ n := fun h => hne ((Nat.dvd_prime keys.2).mp h |>.resolve_left (by omega))
    rw [row_coeff _ (h0 k) (by omega),if_neg h]

def twist (ε : ℕ → ℕ → ℤ) (k j : ℕ) := (-1:ℤ) ^ (k*j) * ε k j

lemma twist_product (ε : ℕ → ℕ → ℤ) : product (twist ε) = rescale (-1) (product ε) := by
  rw [product,product,map_prod]
  apply prod_congr rfl
  intro k hk
  ext i
  rw [coeff_rescale,signedFactor,signedFactor,coeff_mk,coeff_mk]
  split
  · rename_i hd
    rw [twist,Nat.mul_div_cancel' hd]
  · rw [mul_zero]

lemma normalized {ε : ℕ → ℕ → ℤ} (he : ∀ k j, ε k j = 1 ∨ ε k j = -1)
    (h0 : ∀ k, ε k 0 = 1)
    (hb : ∀ n, seq ε n ∈ ({-1,0,1} : Set ℤ)) :
    ∃ a : ℕ → ℕ → ℤ, (∀ k j, a k j = 1 ∨ a k j = -1) ∧ (∀ k, a k 0 = 1) ∧
      a 1 1 = 1 ∧ ∀ n, seq a n ∈ ({-1,0,1} : Set ℤ) := by
  rcases he 1 1 with h|h
  · exact ⟨ε,he,h0,h,hb⟩
  · refine ⟨twist ε,?_,?_,?_,?_⟩
    · intro k j
      rcases neg_one_pow_eq_or ℤ (k*j) with u|u <;>
        rcases he k j with v|v <;> simp [twist,u,v]
    · intro k
      simp [twist,h0]
    · simp [twist,h]
    · intro n
      by_cases hn : 9 ≤ n
      · have hi := hb n
        rw [seq,coeff_X_pow_mul',if_pos hn] at hi
        rw [seq,coeff_X_pow_mul',if_pos hn,twist_product,coeff_rescale]
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *
        rcases neg_one_pow_eq_or ℤ (n-9) with u|u <;>
          rcases hi with v|v|v <;> simp [u,v]
      · rw [seq,coeff_X_pow_mul',if_neg hn]
        simp

structure Feasible (F P : Series) : Prop where
  f0 : constantCoeff F = 1
  p0 : constantCoeff P = 1
  f1 : coeff 1 F = 1
  fs : ∀ i, coeff i F = 1 ∨ coeff i F = -1
  ps : ∀ i, coeff i P = parityBound i ∨ coeff i P = -parityBound i
  log : ∀ i, |coeff i (ld P - ld F)| ≤ radius i
  src : ∃ a : ℕ → ℕ → ℤ, (∀ k j, a k j = 1 ∨ a k j = -1) ∧ (∀ k, a k 0 = 1) ∧ F = mk (a 1) ∧ P = product a
  primes : ∀ i ∈ ({2,3,5,7} : Finset ℕ), |coeff i (ld P - ld F)| = i

lemma parity_exact {ε : ℕ → ℕ → ℤ} (he : ∀ k j, ε k j = 1 ∨ ε k j = -1)
    (hb : ∀ n, seq ε n ∈ ({-1,0,1} : Set ℤ)) (i : ℕ) :
    coeff i (product ε) = parityBound i ∨ coeff i (product ε) = -parityBound i := by
  have hflat := hb (i+9)
  rw [seq,coeff_X_pow_mul] at hflat
  have h := support_bound he hb i
  have hr : red (product ε) = red unsigned := by
    have hu : red unsigned * (Q : S) = 1 := inverse (ε := fun _ _ => 1) (fun _ _ => Or.inl rfl)
    calc
      _ = red (product ε) * (red unsigned * (Q : S)) := by rw [hu,mul_one]
      _ = red unsigned * (red (product ε) * (Q : S)) := by ring
      _ = red unsigned := by rw [inverse he,mul_one]
  have hc : ((coeff i (product ε) : ℤ) : ZMod 2) = (coeff i unsigned : ℤ) := by
    simpa only [red,coeff_map,Int.coe_castRingHom] using congrArg (coeff i) hr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hflat
  unfold parityBound at *
  split
  · rename_i hh
    rw [if_pos hh] at h
    exact Or.inl (abs_nonpos_iff.mp h)
  · rename_i hh
    have hn : coeff i (product ε) ≠ 0 := by
      intro hz
      rw [hz,Int.cast_zero] at hc
      exact hh ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc.symm)
    omega

theorem pair_of_solution {ε : ℕ → ℕ → ℤ} (he : ∀ k j, ε k j = 1 ∨ ε k j = -1)
    (h0 : ∀ k, ε k 0 = 1)
    (hb : ∀ n, seq ε n ∈ ({-1,0,1} : Set ℤ)) :
    ∃ F P : Series, Feasible F P := by
  obtain ⟨a,ha,hc,hf,h⟩ := normalized he h0 hb
  refine ⟨mk (a 1),product a,?_,?_,?_,?_,parity_exact ha h,log_constraint ha hc,⟨a,ha,hc,rfl,rfl⟩,
    fun _ hn => small_prime ha hc hn⟩
  · simpa [←coeff_zero_eq_constantCoeff] using hc 1
  · rw [product,map_prod]
    exact prod_eq_one (fun k _ => const_signed k (hc k))
  · exact (coeff_mk _ _).trans hf
  · intro i
    rw [coeff_mk]
    exact ha 1 i

end
end PartitionNine.PF

/-! Integer evaluation at 1/B with all denominators cleared. -/

namespace PartitionNine.PF
open PowerSeries Finset
noncomputable section

def rev (B : ℤ) (d : ℕ) (a : Series) : ℤ :=
  ∑ i ∈ range (d+1), coeff i a * B^(d-i)

def narrow (d : ℕ) (a : Series) : Prop := ∀ i, d < i → coeff i a = 0

lemma narrow_keep (d : ℕ) (a : Series) : narrow d (keep d a) := by
  intro i hi
  rw [keep_coeff,if_neg (by omega)]

lemma rev_keep (B : ℤ) (d : ℕ) (a : Series) : rev B d (keep d a) = rev B d a := by
  apply sum_congr rfl
  intro i hi
  rw [keep_coeff,if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma rev_sub (B : ℤ) (h : ℕ) (a b : Series) :
    rev B h (a-b) = rev B h a - rev B h b := by
  simp only [rev,map_sub,sub_mul,sum_sub_distrib]

lemma rev_extend {a : Series} {d : ℕ} (ha : narrow d a) (B : ℤ) (n : ℕ) :
    rev B (d+n) a = rev B d a * B^n := by
  rw [rev,rev,sum_mul]
  have hsub : range (d+1) ⊆ range (d+n+1) := range_mono (by omega)
  rw [←sum_subset hsub (f := fun i => coeff i a * B^(d+n-i)) (by
    intro i _ hi
    simp only [mem_range] at hi
    rw [ha i (by omega),zero_mul])]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show d+n-i = d-i+n by omega,pow_add,mul_assoc]

lemma rev_mul {a b : Series} {d e : ℕ} (ha : narrow d a) (hb : narrow e b)
    (B : ℤ) : rev B (d+e) (a*b) = rev B d a * rev B e b := by
  have inner (n : ℕ) :
      coeff n (a*b) * B^(d+e-n) =
        ∑ i ∈ range (d+1), if i ≤ n then coeff i a * coeff (n-i) b * B^(d+e-n) else 0 := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i a * coeff j b),sum_mul]
    by_cases h : d ≤ n
    · rw [←sum_subset (range_mono (Nat.succ_le_succ h))
        (f := fun i => coeff i a * coeff (n-i) b * B^(d+e-n)) (by
          intro i _ hi
          simp only [mem_range] at hi
          rw [ha i (by omega),zero_mul,zero_mul])]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [if_pos (by omega)]
    · rw [←sum_subset (range_mono (Nat.succ_le_succ (Nat.le_of_not_ge h)))
        (f := fun i => if i ≤ n then coeff i a * coeff (n-i) b * B^(d+e-n) else 0) (by
          intro i _ hi
          simp only [mem_range] at hi
          rw [if_neg (by omega)])]
      apply sum_congr rfl
      intro i hi
      rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]
  unfold rev
  simp_rw [inner]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  rw [show d+e+1 = i+(d-i+e+1) by omega, sum_range_add,
      sum_eq_zero (s := range i) (by
        intro j hj
        have := mem_range.mp hj
        rw [if_neg (by omega)]),zero_add,mul_sum]
  rw [←sum_subset (range_mono (show e+1 ≤ d-i+e+1 by omega))
     (f := fun j => if i ≤ i+j then coeff i a * coeff (i+j-i) b * B^(d+e-(i+j)) else 0) (by
       intro j _ hj
       simp only [mem_range] at hj
       rw [Nat.add_sub_cancel_left,hb j (by omega),mul_zero,zero_mul,ite_self])]
  refine sum_congr rfl ?_
  intro j hj
  have := mem_range.mp hj
  rw [if_pos (by omega),Nat.add_sub_cancel_left,show d+e-(i+j) = d-i+(e-j) by omega,pow_add]
  ring

end
end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset
noncomputable section

lemma rev_small {B : ℤ} (hB : 1 ≤ B) {a : Series} {d n : ℕ} {C : ℤ}
    (hc : 0 ≤ C) (ha : ∀ i ≤ n, coeff i a = 0) (hb : ∀ i ≤ d+n, |coeff i a| ≤ C) :
    |rev B (d+n) a| * B ≤ (↑(d+n+1 : ℕ) : ℤ) * (C * B^d) := by
  rw [rev]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by omega : 0 ≤ B)).trans ?_
  rw [sum_mul]
  conv_rhs => rw [← nsmul_eq_mul,←card_range (d+n+1),←sum_const]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  by_cases hin : i ≤ n
  · rw [ha i hin,zero_mul,abs_zero,zero_mul]
    positivity
  · rw [abs_mul,abs_of_pos (pow_pos (by omega : 0 < B) _),mul_assoc,←pow_succ]
    exact mul_le_mul (hb _ (by omega)) (pow_le_pow_right₀ hB (by omega)) (by positivity) hc

lemma rev_one (B : ℤ) (d : ℕ) : rev B d 1 = B^d := by
  rw [rev,sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro j _ hj
    simp [coeff_one,hj]

lemma rev_lower {B : ℤ} {a : Series} {d : ℕ} (hB : 2*((d:ℤ)+1) ≤ B)
    (ha : constantCoeff a = 1) (h : ∀ i, |coeff i a| ≤ 1) :
    B^d ≤ 2 * rev B d a := by
  have hB' : 1 ≤ B := by omega
  have hs := rev_small (a := a-1) (d := d) (n := 0) (C := 1) hB' (by decide)
  have hk (i : ℕ) (_ : i ≤ d+0) : |coeff i (a-1)| ≤ 1 := by
    by_cases hz : i = 0
    · subst i
      simp [ha]
    · simpa [coeff_one,hz] using h i
  specialize hs (by
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [ha]) hk
  rw [Nat.add_zero,rev_sub,rev_one,one_mul] at hs
  push_cast at hs
  have hlo := (le_abs_self (rev B d 1 - rev B d a))
  rw [rev_one,abs_sub_comm] at hlo
  have hu := (mul_le_mul_of_nonneg_right hlo (by omega : 0 ≤ B)).trans hs
  apply le_of_mul_le_mul_left _ (by omega : 0 < B)
  nlinarith [mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ B^d)]

lemma mul_bound {a b : Series} {t : ℕ} {C : ℤ}
    (ha : ∀ i, |coeff i a| ≤ 1) (hb : ∀ i, |coeff i b| ≤ C)
    (hc : 0 ≤ C) (i : ℕ) (hi : i ≤ t) :
    |coeff i (a*b)| ≤ ((t:ℤ)+1)*C := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _j ∈ range (i+1), C)
  · apply sum_le_sum
    intro j hj
    rw [abs_mul]
    simpa using mul_le_mul (ha j) (hb (i-j)) (abs_nonneg _) (by decide : (0:ℤ) ≤ 1)
  · rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by omega) hc

def err (d h : ℕ) (C : ℤ) : ℤ := (d+h+1 : ℤ)*((d+h+1 : ℤ)*C + C)

theorem rev_error {B : ℤ} (hB : 1 ≤ B) {a b g : Series} {d h n : ℕ} {C : ℤ}
    (ha : narrow d a) (hb : narrow d b) (he : a*g = b)
    (ha' : ∀ i, |coeff i a| ≤ 1) (hb' : ∀ i, |coeff i b| ≤ C)
    (hg : ∀ i ≤ h, |coeff i g| ≤ C) (hn : n ≤ h) :
    |rev B d b * B^n - rev B d a * rev B n g| * B ≤ err d h C * B^d := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb' 0)
  have hv : ∀ i, |coeff i (keep n g)| ≤ C := by
    intro i
    rw [keep_coeff]
    split
    · exact hg i (by omega)
    · simpa
  have eq : ∀ i ≤ n, coeff i (b-a*keep n g) = 0 := by
    intro i hi
    rw [←he,map_sub,sub_eq_zero,coeff_mul,coeff_mul]
    apply sum_congr rfl
    rintro ⟨j,l⟩ hj
    have : j+l=i := by simpa using hj
    rw [keep_coeff,if_pos (show l ≤ n by omega)]
  have bd (i : ℕ) (hi : i ≤ d+n) :
      |coeff i (b-a*keep n g)| ≤ (d+h+1 : ℤ)*C+C := by
    rw [map_sub,abs_sub_comm]
    exact (abs_sub _ _).trans (add_le_add
      (mul_bound (t := d+h) ha' hv hc i (by omega) |>.trans_eq (by push_cast; ring)) (hb' i))
  have e := rev_small hB (by positivity) eq bd
  rw [rev_sub,rev_extend hb,rev_mul ha (narrow_keep n g),rev_keep] at e
  exact e.trans (by
    rw [err,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity))

end
end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset
noncomputable section

def word (B : ℤ) (m : ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range m, w i * B^i

def nearest (x y : ℤ) : ℤ := (2*x+y)/(2*y)

lemma nearest_exact {x y z : ℤ} (h : 2 * |x - y*z| < y) :
    nearest x y = z := by
  have h1 := neg_le_abs (x - y*z)
  have h2 := le_abs_self (x - y*z)
  have h3 := abs_nonneg (x - y*z)
  rw [nearest,show 2*x+y = (2*(x-y*z)+y)+(2*y)*z by ring,
    Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

lemma word_col (B : ℤ) (m : ℕ) (w : ℕ → ℤ) (g : Series) :
    word B m (col m w g) = ∑ n ∈ range m, w n * rev B n g := by
  unfold word col
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have hs : range (n+1) ⊆ range m := range_mono (mem_range.mp hn)
  rw [←sum_subset hs (f := fun i =>
      (if i ≤ n then w n * coeff (n-i) g else 0) * B^i) (by
        intro i _ hi
        simp only [mem_range] at hi
        rw [if_neg (by omega),zero_mul])]
  rw [rev,←sum_range_reflect (fun j => coeff j g * B^(n-j)) (n+1),mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [if_pos h,Nat.add_sub_cancel,Nat.sub_sub_self h,mul_assoc]

lemma weighted_error {B : ℤ} (hB : 1 ≤ B) {a b g : Series} {d h : ℕ} {C E : ℤ}
    {w : ℕ → ℤ} (hw : ∀ i ≤ h, |w i| ≤ E)
    (ha : narrow d a) (hb : narrow d b) (he : a*g = b)
    (ha' : ∀ i, |coeff i a| ≤ 1) (hb' : ∀ i, |coeff i b| ≤ C)
    (hg : ∀ i ≤ h, |coeff i g| ≤ C) :
    |rev B d b * word B (h+1) w - rev B d a * word B (h+1) (col (h+1) w g)| * B
      ≤ ((h:ℤ)+1) * E * err d h C * B^d := by
  rw [word_col,word,mul_sum,mul_sum,←sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by omega : 0 ≤ B)).trans ?_
  rw [sum_mul]
  apply le_trans (b := ∑ _i ∈ range (h+1), E * (err d h C * B^d))
  · apply sum_le_sum
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show rev B d b * (w i * B^i) - rev B d a * (w i * rev B i g) =
        w i * (rev B d b * B^i - rev B d a * rev B i g) by ring,
        abs_mul,mul_assoc]
    exact mul_le_mul (hw _ hi') (rev_error hB ha hb he ha' hb' hg hi') (by positivity)
      ((abs_nonneg _).trans (hw 0 (Nat.zero_le _)))
  · rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

theorem one_division {B : ℤ} {a b g : Series} {d h : ℕ} {C E : ℤ}
    {w : ℕ → ℤ} (hw : ∀ i ≤ h, |w i| ≤ E)
    (ha : narrow d a) (hb : narrow d b) (he : a*g = b)
    (h0 : constantCoeff a = 1)
    (ha' : ∀ i, |coeff i a| ≤ 1) (hb' : ∀ i, |coeff i b| ≤ C)
    (hg : ∀ i ≤ h, |coeff i g| ≤ C)
    (hB : 2*((d:ℤ)+1) ≤ B) (hE : 4 * (((h:ℤ)+1) * E * err d h C) < B) :
    nearest (rev B d b * word B (h+1) w) (rev B d a) =
    word B (h+1) (col (h+1) w g) := by
  have hB' : 1 ≤ B := by omega
  have ht := weighted_error hB' hw ha hb he ha' hb' hg
  have hl := mul_le_mul_of_nonneg_right (rev_lower hB h0 ha') (by omega : 0 ≤ B)
  have hu := mul_lt_mul_of_pos_right hE (by positivity : 0 < B^d)
  apply nearest_exact
  apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ B)
  nlinarith

end
end PartitionNine.PF

namespace PartitionNine.PF
open Finset
noncomputable section

def nword (B m : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range m, w i * B^i

lemma nword_succ (B m : ℕ) (w : ℕ → ℕ) :
    nword B (m+1) w = w 0 + B * nword B m (fun i => w (i+1)) := by
  rw [nword,sum_range_succ',nword,mul_sum,pow_zero,mul_one,add_comm]
  apply congrArg (w 0 + ·)
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

lemma split_and {r a b : ℕ} (x y : ℕ) (ha : a < 2^r) (hb : b < 2^r) :
    ((a+2^r*x) &&& (b+2^r*y)) = (a &&& b)+2^r*(x &&& y) := by
  have h (i j : ℕ) : (i &&& j) / 2^r = i / 2^r &&& (j / 2^r) := by
    simp only [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib]
  rw [← Nat.mod_add_div ((a+2^r*x) &&& (b+2^r*y)) (2^r),Nat.and_mod_two_pow,h,
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,zero_add,zero_add]

lemma nword_and {r m : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < m, f i < 2^r) (hg : ∀ i < m, g i < 2^r) :
    (nword (2^r) m f &&& nword (2^r) m g) = nword (2^r) m (fun i => f i &&& g i) := by
  induction m generalizing f g with
  | zero => simp [nword]
  | succ m ih =>
    rw [nword_succ,nword_succ,nword_succ,
      split_and _ _ (hf 0 (by omega)) (hg 0 (by omega))]
    rw [ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]

lemma nword_times (B m t : ℕ) (f : ℕ → ℕ) :
    nword B m f * t = nword B m (fun i => f i * t) := by
  rw [nword,nword,sum_mul]
  exact sum_congr rfl (fun i _ => by ring)

lemma cast_nword (B m : ℕ) (f : ℕ → ℕ) :
    (nword B m f : ℤ) = word B m (fun i => f i) := by
  simp only [nword,word,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

lemma word_cast {B m : ℕ} {f : ℕ → ℤ} (hf : ∀ i < m, 0 ≤ f i) :
    word B m f = (nword B m (fun i => (f i).toNat) : ℤ) := by
  rw [cast_nword]
  apply sum_congr rfl
  intro i hi
  simp only [Int.toNat_of_nonneg (hf i (mem_range.mp hi))]

lemma halfbit {r x : ℕ} (h : x < 2^(r+1)) :
    (x &&& 2^r) = (if 2^r ≤ x then 1 else 0)*2^r := by
  rw [pow_succ] at h
  split
  · rename_i hr
    have hu := split_and (r := r) 1 1 (show x-2^r < 2^r by omega) (show 0 < 2^r by positivity)
    rw [mul_one,show x-2^r+2^r=x by omega,zero_add,Nat.and_zero,zero_add,Nat.and_self,
      mul_one] at hu
    simpa using hu
  · rename_i hr
    have hu := split_and (r := r) 0 1 (show x < 2^r by omega) (show 0 < 2^r by positivity)
    simpa using hu

def heads (r m : ℕ) : ℕ := nword (2^(r+1)) m (fun _ => 2^r)

def positive (r m x : ℕ) : ℕ :=
  let s := x &&& heads r m
  (x &&& (s / 2^r * (2^(r+1)-1))) - s

lemma halfbit_all {r m : ℕ} {f : ℕ → ℕ} (hf : ∀ i < m, f i < 2^(r+1)) :
    (nword (2^(r+1)) m f &&& heads r m) =
    nword (2^(r+1)) m (fun i => if 2^r ≤ f i then 1 else 0) * 2^r := by
  rw [heads,nword_and hf (by
        intro i _
        rw [pow_succ]
        have : 0 < 2^r := by positivity
        omega),
    nword_times]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [halfbit (hf i (mem_range.mp hi))]

lemma positive_all {r m : ℕ} {f : ℕ → ℕ} (hf : ∀ i < m, f i < 2^(r+1)) :
    positive r m (nword (2^(r+1)) m f) =
      nword (2^(r+1)) m (fun i => f i - 2^r) := by
  simp only [positive,halfbit_all hf,Nat.mul_div_cancel _ (by positivity : 0 < 2^r)]
  simp only [nword_times]
  rw [nword_and hf (by
    intro i _
    split
    · rw [one_mul]
      exact Nat.sub_lt (by positivity) (by decide)
    · rw [zero_mul]
      positivity)]
  apply Nat.sub_eq_of_eq_add
  unfold nword
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  dsimp only
  split
  · rename_i h
    rw [one_mul,Nat.and_two_pow_sub_one_of_lt_two_pow (hf i (mem_range.mp hi)),one_mul,
        ←add_mul,Nat.sub_add_cancel h]
  · rename_i h
    simp [Nat.sub_eq_zero_of_le (by omega : f i ≤ 2^r)]

end
end PartitionNine.PF

namespace PartitionNine.PF
open Finset
noncomputable section

def magnitude (r m : ℕ) (z : ℤ) : ℕ :=
  (2 * (positive r m (z + (heads r m : ℤ)).toNat : ℤ) - z).toNat

lemma offset_word {r m : ℕ} {f : ℕ → ℤ} (h : ∀ i < m, |f i| < 2^r) :
    word (2^(r+1)) m f + (heads r m : ℤ) =
      nword (2^(r+1)) m (fun i => (f i + 2^r).toNat) := by
  rw [heads,cast_nword,cast_nword]
  push_cast
  unfold word
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := abs_lt.mp (h i (mem_range.mp hi))
  dsimp only
  rw [←add_mul, Int.toNat_of_nonneg (by omega)]

theorem magnitude_word {r m : ℕ} {f : ℕ → ℤ} (h : ∀ i < m, |f i| < 2^r) :
    magnitude r m (word (2^(r+1)) m f) = nword (2^(r+1)) m (fun i => |f i|.toNat) := by
  have hf (i : ℕ) (hi : i < m) : (f i + 2^r).toNat < 2^(r+1) := by
    have := abs_lt.mp (h i hi)
    rw [Int.toNat_lt' (by positivity),Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    have hb : (0 : ℤ) < 2^r := by positivity
    omega
  rw [magnitude, offset_word h,Int.toNat_natCast, positive_all hf]
  apply (show ∀ {x : ℤ} {y : ℕ}, x = y → x.toNat = y by
    intro x y e
    rw [e,Int.toNat_natCast])
  rw [cast_nword,cast_nword]
  push_cast
  unfold word
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have := abs_lt.mp (h i (mem_range.mp hi))
  dsimp only
  rw [←mul_assoc,←sub_mul, Int.toNat_of_nonneg (abs_nonneg _)]
  congr 1
  have key : ((2^r : ℕ) : ℤ) = 2^r := by push_cast; rfl
  rcases le_total (f i) 0 with u|u
  · rw [abs_of_nonpos u]
    omega
  · rw [abs_of_nonneg u]
    omega

def selector (B m : ℕ) (q : ℕ → ℕ) : ℕ := nword B m q * (B-1)

lemma select_word {r m : ℕ} {q f : ℕ → ℕ}
    (hq : ∀ i < m, q i = 0 ∨ q i = 1) (hf : ∀ i < m, f i < 2^r) :
    (nword (2^r) m f &&& selector (2^r) m q) = nword (2^r) m (fun i => q i * f i) := by
  rw [selector,nword_times,nword_and hf (by
    intro i hi
    have : 0 < 2^r := by positivity
    rcases hq i hi with h|h <;> rw [h] <;> simp)]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rcases hq i (mem_range.mp hi) with h|h
  · simp [h]
  · rw [h,one_mul,one_mul,Nat.and_two_pow_sub_one_of_lt_two_pow (hf i (mem_range.mp hi))]

lemma nword_sum {B : ℕ} (h : 1 ≤ B) (m : ℕ) (f : ℕ → ℕ) :
    nword B m f ≡ ∑ i ∈ range m, f i [MOD B-1] := by
  have hb : B ≡ 1 [MOD B-1] := by
    change B%(B-1)=1%(B-1)
    conv_lhs => lhs; rw [show B=1+(B-1) by omega]
    rw [Nat.add_mod_right]
  induction m with
  | zero => simp [nword,Nat.ModEq]
  | succ m ih =>
    rw [nword,sum_range_succ,sum_range_succ]
    have he := (Nat.ModEq.refl (f m) (n := B-1)).mul (hb.pow m)
    exact ih.add (by simpa using he)

theorem column_mass {r m : ℕ} {q : ℕ → ℕ} {f : ℕ → ℤ}
    (hq : ∀ i < m, q i = 0 ∨ q i = 1)
    (hf : ∀ i < m, |f i| < 2^r)
    (hs : (∑ i ∈ range m, (q i:ℤ) * |f i|) < 2^(r+1)-1) :
    (((magnitude r m (word (2^(r+1)) m f) &&& selector (2^(r+1)) m q) %
        (2^(r+1)-1) : ℕ) : ℤ) = ∑ i ∈ range m, (q i:ℤ) * |f i| := by
  have hv (i : ℕ) (hi : i < m) : |f i|.toNat < 2^(r+1) := by
    have h := hf i hi
    have hx := abs_nonneg (f i)
    rw [Int.toNat_lt' (by positivity),Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    omega
  have hc : ((∑ i ∈ range m, q i * |f i|.toNat : ℕ) : ℤ) = ∑ i ∈ range m, (q i:ℤ) * |f i| := by
    simp [Int.toNat_of_nonneg (abs_nonneg _)]
  have hpos : 1 ≤ (2:ℕ)^(r+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [magnitude_word hf,select_word hq hv,(nword_sum hpos m _),
    Nat.mod_eq_of_lt (by
      apply Int.ofNat_lt.mp
      rw [hc,Nat.cast_sub hpos]
      push_cast
      exact hs),hc]

end
end PartitionNine.PF

namespace PartitionNine.PF
open Finset PowerSeries
noncomputable section

lemma recip_bound {a : Series} (ha : constantCoeff a = 1)
    (hb : ∀ i, |coeff i a| ≤ 1) (n : ℕ) :
    |coeff n (recip a)| ≤ 2^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hr := congrArg (coeff n) (mul_recip ha)
    rw [mul_comm, coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (recip a) * coeff j a), sum_range_succ, Nat.sub_self,
      coeff_zero_eq_constantCoeff, ha, mul_one] at hr
    rw [show coeff n (recip a) = coeff n (1 : Series) -
        ∑ i ∈ range n, coeff i (recip a) * coeff (n-i) a by linear_combination hr]
    have h1 : |coeff n (1 : Series)| ≤ 1 := by rw [coeff_one]; split <;> simp
    have h2 : |∑ i ∈ range n, coeff i (recip a) * coeff (n-i) a| ≤ 2^n - 1 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply le_trans (b := ∑ i ∈ range n, (2:ℤ)^i)
      · apply sum_le_sum
        intro i hi
        rw [abs_mul]
        apply le_trans _ (ih i (mem_range.mp hi))
        simpa using mul_le_mul_of_nonneg_left (hb (n-i)) (abs_nonneg (coeff i (recip a)))
      · have h := two_sum n
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,mul_one] at h
        omega
    exact (abs_sub _ _).trans (by omega)

lemma ld_plus_bound {a : Series} (ha : constantCoeff a = 1)
    (hb : ∀ i, |coeff i a| ≤ 1) (n : ℕ) :
    |coeff n (1 + ld a)| ≤ 2^n := by
  have h1 : |coeff n (1 : Series)| ≤ 1 := by rw [coeff_one]; split <;> simp
  rw [map_add]
  have h2 := ld_bound ha hb n
  exact (abs_add_le _ _).trans (by omega)

lemma euler_plus_bound {a : Series} {d h : ℕ} (hd : d ≤ h)
    (ha : narrow d a) (hb : ∀ i, |coeff i a| ≤ 1) (n : ℕ) :
    |coeff n (a + euler a)| ≤ 2^h := by
  rw [map_add,euler_coeff]
  by_cases hi : n ≤ d
  · have he := (abs_add_le (coeff n a) ((n:ℤ)*coeff n a))
    rw [abs_mul,Int.abs_natCast] at he
    have hp : (h:ℤ) < 2^h := by exact_mod_cast Nat.lt_two_pow_self
    have hn := mul_le_mul_of_nonneg_left (hb n) (Int.natCast_nonneg n)
    have hh := hb n
    omega
  · rw [ha _ (by omega),mul_zero,zero_add,abs_zero]
    positivity

lemma narrow_euler_plus {a : Series} {d : ℕ} (ha : narrow d a) :
    narrow d (a + euler a) := by
  intro i hi
  rw [map_add,euler_coeff,ha i hi,mul_zero,zero_add]

lemma col_bound {m : ℕ} {w : ℕ → ℤ} {g : Series} {E C : ℤ}
    (hw : ∀ i < m, |w i| ≤ E) (hg : ∀ i < m, |coeff i g| ≤ C)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (j : ℕ) :
    |col m w g j| ≤ (m:ℤ) * (E*C) := by
  unfold col
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [←nsmul_eq_mul,←card_range m,←sum_const]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  split
  · rw [abs_mul]
    exact mul_le_mul (hw _ this) (hg _ (by omega)) (abs_nonneg _) hE
  · rw [abs_zero]
    positivity

def base (r : ℕ) : ℤ := 2^(r+1)
def height (h : ℕ) : ℤ := 2^h
def scale (h : ℕ) (W : ℤ) : ℤ := ((h:ℤ)+1)*W
def size (h : ℕ) (W : ℤ) : ℤ := ((h:ℤ)+1)*(scale h W * height h)

structure Fits (r d h : ℕ) (W : ℤ) : Prop where
  hd : d ≤ h
  hw : 0 ≤ W
  hb : 2*((d:ℤ)+1) ≤ base r
  he : 4 * (((h:ℤ)+1) * scale h W * err d h (height h)) < base r
  hi : 2 * size h W < 2^r
  hs : ((h:ℤ)+1) * size h W < base r - 1

lemma scale_le {h : ℕ} {W : ℤ} (hw : 0 ≤ W) : W ≤ scale h W := by
  unfold scale
  nlinarith [(Int.natCast_nonneg h)]

lemma scaled_weights {h : ℕ} {W : ℤ} {w : ℕ → ℤ} (hw : ∀ i ≤ h, |w i| ≤ W)
    (i : ℕ) (hi : i ≤ h) : |w i * (i:ℤ)| ≤ scale h W := by
  rw [abs_mul,Int.abs_natCast,scale,mul_comm]
  exact mul_le_mul (by omega) (hw i hi) (abs_nonneg _) (by positivity)

end
end PartitionNine.PF

namespace PartitionNine.PF
open Finset PowerSeries
noncomputable section

def centered (r : ℕ) (z : ℤ) : ℤ := (z + 2^r) % base r - 2^r
def readLD (a b w : ℤ) : ℤ := nearest (b*w) a
def readCost (r m mask : ℕ) (a u : ℤ) : ℤ :=
  ((magnitude r m (nearest u a) &&& mask) % (2^(r+1)-1) : ℕ)

lemma centered_word {r h : ℕ} {f g : ℕ → ℤ} (hs : |f 0 - g 0| < 2^r) :
    centered r (word (base r) (h+1) f - word (base r) (h+1) g) = f 0 - g 0 := by
  have sp (v : ℕ → ℤ) : word (base r) (h+1) v =
      v 0 + (base r) * word (base r) h (fun i => v (i+1)) := by
    rw [word,sum_range_succ',word,mul_sum,pow_zero,mul_one,add_comm]
    apply congrArg (v 0 + ·)
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  rw [centered,sp,sp,show f 0 + base r * word (base r) h (fun i => f (i+1)) -
      (g 0 + base r * word (base r) h (fun i => g (i+1))) + 2^r =
      (f 0 - g 0 + 2^r) + base r * (word (base r) h (fun i => f (i+1)) -
      word (base r) h (fun i => g (i+1))) by ring,Int.add_mul_emod_self_left]
  have hh := abs_lt.mp hs
  rw [base,pow_succ,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]

lemma col_zero (m : ℕ) (w : ℕ → ℤ) (g : Series) :
    col m w g 0 = pairing m w g := by simp [col,pairing]

lemma plus_pack {r d h : ℕ} {W : ℤ} {w : ℕ → ℤ} {a : Series}
    (fit : Fits r d h W) (hw : ∀ i ≤ h, |w i| ≤ W) (ha : narrow d a)
    (h0 : constantCoeff a = 1) (hf : ∀ i, |coeff i a| ≤ 1) :
    readLD (rev (base r) d a) (rev (base r) d (a + euler a))
      (word (base r) (h+1) w) =
      word (base r) (h+1) (col (h+1) w (1 + ld a)) := by
  apply one_division (C := height h) (E := scale h W)
    (fun i hi => (hw i hi).trans (scale_le fit.hw)) ha (narrow_euler_plus ha)
    _ h0 hf (euler_plus_bound fit.hd ha hf) _ fit.hb fit.he
  · rw [mul_add,mul_one,mul_comm a (ld a),ld_mul_self h0]
  · intro i hi
    exact (ld_plus_bound h0 hf i).trans (pow_le_pow_right₀ (by decide) hi)

lemma column_size {h : ℕ} {W : ℤ} {w : ℕ → ℤ} {g : Series}
    (hW : 0 ≤ W) (hw : ∀ i ≤ h, |w i| ≤ scale h W)
    (hg : ∀ i, |coeff i g| ≤ 2^i) (j : ℕ) :
    |col (h+1) w g j| ≤ size h W := by
  unfold size
  rw [←Nat.cast_add_one]
  exact col_bound (fun i hi => hw i (by omega))
    (fun i hi => (hg i).trans (pow_le_pow_right₀ (by decide) (by omega : i ≤ h)))
    (hW.trans (scale_le hW)) (by positivity) j

theorem read_bound {r d h : ℕ} {W : ℤ} {w : ℕ → ℤ} {a b : Series}
    (fit : Fits r d h W) (hw : ∀ i ≤ h, |w i| ≤ W)
    (ha : narrow d a) (hb : narrow d b)
    (ha0 : constantCoeff a = 1) (hb0 : constantCoeff b = 1)
    (hfa : ∀ i, |coeff i a| ≤ 1) (hfb : ∀ i, |coeff i b| ≤ 1) :
    centered r (readLD (rev (base r) d a) (rev (base r) d (a + euler a))
      (word (base r) (h+1) w) -
      readLD (rev (base r) d b) (rev (base r) d (b + euler b))
      (word (base r) (h+1) w)) = pairing (h+1) w (ld a - ld b) := by
  have hww := fun i hi => (hw i hi).trans (scale_le (h := h) fit.hw)
  have hA := column_size fit.hw hww (ld_plus_bound ha0 hfa) 0
  have hB := column_size fit.hw hww (ld_plus_bound hb0 hfb) 0
  rw [plus_pack fit hw ha ha0 hfa,plus_pack fit hw hb hb0 hfb,
    centered_word ((abs_sub _ _).trans_lt ((add_le_add hA hB).trans_lt (by
      rw [←two_mul]
      exact fit.hi))),col_zero,col_zero,←pairing_sub]
  congr 1
  abel

lemma inv_pack {r d h : ℕ} {W : ℤ} {w : ℕ → ℤ} {a : Series}
    (fit : Fits r d h W) (hw : ∀ i ≤ h, |w i| ≤ W) (ha : narrow d a)
    (h0 : constantCoeff a = 1) (hf : ∀ i, |coeff i a| ≤ 1) :
    nearest ((base r)^d * word (base r) (h+1) (fun i => w i*i)) (rev (base r) d a) =
    word (base r) (h+1) (col (h+1) (fun i => w i*i) (recip a)) := by
  have hn : narrow d 1 := by intro i hi; simp [coeff_one,show i ≠ 0 by omega]
  have h1 (i : ℕ) : |coeff i (1 : Series)| ≤ height h := by
    have hl : (1:ℤ) ≤ 2^h := one_le_pow₀ (by decide)
    rw [coeff_one,height]
    split <;> simp
    omega
  have hh := one_division (scaled_weights hw) ha hn (mul_recip h0) h0 hf h1
    (fun i hi => (recip_bound h0 hf i).trans (pow_le_pow_right₀ (by decide) hi))
    fit.hb fit.he
  simpa only [rev_one] using hh

theorem read_cost {r d h : ℕ} {W : ℤ} {w : ℕ → ℤ} {a : Series} {q : ℕ → ℕ}
    (fit : Fits r d h W) (hw : ∀ i ≤ h, |w i| ≤ W) (ha : narrow d a)
    (h0 : constantCoeff a = 1) (hf : ∀ i, |coeff i a| ≤ 1)
    (hq : ∀ i < h+1, q i = 0 ∨ q i = 1) :
    readCost r (h+1) (selector (2^(r+1)) (h+1) q) (rev (base r) d a)
      ((base r)^d * word (base r) (h+1) (fun i => w i*i)) =
     ∑ i ∈ range (h+1), (q i:ℤ)*|col (h+1) (fun j => w j*j) (recip a) i| := by
  have hi := column_size fit.hw (scaled_weights hw) (recip_bound h0 hf)
  rw [readCost,inv_pack fit hw ha h0 hf]
  apply column_mass hq
  · intro i _
    have b := hi i
    have u := fit.hi
    have c := abs_nonneg (col (h+1) (fun i => w i*i) (recip a) i)
    omega
  · refine lt_of_le_of_lt ?_ fit.hs
    rw [←Nat.cast_add_one]
    conv_rhs => rw [←nsmul_eq_mul,←card_range (h+1),←sum_const]
    apply sum_le_sum
    intro i ih
    have hc := hi i
    rcases hq i (mem_range.mp ih) with hq'|hq'
    · rw [hq',Nat.cast_zero,zero_mul]
      exact (abs_nonneg _).trans hc
    · rw [hq',Nat.cast_one,one_mul]
      exact hc

end
end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset

structure Prefix where
  val : ℤ
  slope : ℤ

noncomputable section

def encode (r d : ℕ) (a : Series) : Prefix :=
  let k := keep d a
  ⟨rev (base r) d k, rev (base r) d (k+euler k)⟩

def outBits (d i : ℕ) := if i ≤ d then 0 else (parityBound i).toNat

def firstBits (d i : ℕ) : ℕ := if i ≤ d then 0 else 1

lemma outBits_ok (d i : ℕ) : outBits d i = 0 ∨ outBits d i = 1 := by
  unfold outBits parityBound
  split_ifs <;> simp

lemma firstBits_ok (d i : ℕ) : firstBits d i = 0 ∨ firstBits d i = 1 := by
  unfold firstBits
  split <;> simp

lemma Feasible.bf {F P : Series} (s : Feasible F P) (i : ℕ) :
    |coeff i F| ≤ 1 := by
  rcases s.fs i with e|e <;> simp [e]

lemma Feasible.bp {F P : Series} (s : Feasible F P) (i : ℕ) :
    |coeff i P| ≤ parityBound i := by
  rcases s.ps i with e|e <;> rw [e,parityBound] <;> split <;> simp

lemma small_keep {a : Series} (s : ∀ i, |coeff i a| ≤ 1) (d i : ℕ) :
    |coeff i (keep d a)| ≤ 1 := by
  rw [keep_coeff]
  split
  · exact s i
  · simp

lemma Feasible.pk {F P : Series} (s : Feasible F P) (d i : ℕ) :
    |coeff i (keep d P)| ≤ 1 :=
  small_keep (fun j => (s.bp j).trans (by rw [parityBound]; split <;> simp)) d i

end
end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset

def beta (i : ℕ) : ℕ :=
  if Nat.testBit 0xf93486158e57932106ccec4b15b8f27a9ff006a1623b7f4bc14a360188e89d4fb i then 1 else 0

def oneRadius (n k : ℕ) : ℤ := if n % k = 0 then k * ((2:ℤ)^(n/k)-1) else 0

def rad (n : ℕ) : ℤ :=
  oneRadius n 2 + (oneRadius n 3 + (oneRadius n 4 + (oneRadius n 5 +
    (oneRadius n 6 + (oneRadius n 7 + (oneRadius n 8 + oneRadius n 9))))))

lemma rad_ok (n : ℕ) : rad n = radius n := by
  have key (j : ℕ) : oneRadius n j = partBound n j := by
    simp [oneRadius,partBound,Nat.dvd_iff_mod_eq_zero]
  have I : Icc 2 9 = ({2,3,4,5,6,7,8,9}:Finset ℕ) := by decide
  simp [rad,key,radius,I]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma beta_check :
    (List.range 220).all (fun i => decide ((beta i : ℤ) =
      if 2 ∣ atPlace (onesCode 220) i then 0 else 1)) = true := by decide +kernel

lemma beta_eq {i : ℕ} (hi : i < 220) : (beta i : ℤ) = parityBound i := by
  have h := of_decide_eq_true ((List.all_eq_true.mp beta_check) i (List.mem_range.mpr hi))
  rw [(ones_ok 220 (by decide)).read (by decide) hi] at h
  exact h

def totalBits (n : ℕ) := (List.range n).foldl (fun x i => x + beta i) 0

lemma beta_le (i : ℕ) : beta i = 0 ∨ beta i = 1 := by
  unfold beta
  split <;> simp

def shiftMask (r d h : ℕ) (bit : ℕ → ℕ) : ℕ :=
   (List.range (h+1)).foldl (fun x i =>
     if i ≤ d then x else x + bit i * (2^(r+1))^i) 0 * (2^(r+1)-1)

lemma mask_spec (r d h : ℕ) (bit : ℕ → ℕ) :
    shiftMask r d h bit = selector (2^(r+1)) (h+1) (fun i => if i ≤ d then 0 else bit i) := by
  unfold shiftMask selector nword
  congr 1
  generalize h+1 = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,sum_range_succ]
    split <;> simp_all

lemma mask_first (r d h : ℕ) :
    shiftMask r d h (fun _ => 1) = selector (2^(r+1)) (h+1) (firstBits d) :=
  mask_spec r d h _

lemma mask_product {r d h : ℕ} (hh : h < 220) :
    shiftMask r d h beta = selector (2^(r+1)) (h+1) (outBits d) := by
  rw [mask_spec,selector,selector,nword,nword]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  simp [outBits,←beta_eq (by omega : i < 220)]

end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset

def push (r n : ℕ) (a : Prefix) (x : ℤ) : Prefix :=
  ⟨a.val * base r + x, a.slope * base r + (n+1:ℤ) * x⟩

def start : Prefix := ⟨1,1⟩

def direct (r d : ℕ) (a b : Prefix) : Bool :=
  let v := (base r)^d
  let x := |centered r (readLD a.val a.slope v - readLD b.val b.slope v)|
  decide (rad d < x ∨ (d ∈ ({2,3,5,7} : Finset ℕ) ∧ x ≠ d))

noncomputable section

lemma rev_step (B : ℤ) (a : Series) (d : ℕ) :
    rev B (d+1) a = rev B d a * B + coeff (d+1) a := by
  rw [rev,rev,sum_range_succ,sum_mul,Nat.sub_self,pow_zero,mul_one]
  apply congrArg (· + coeff (d+1) a)
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show d+1-i=d-i+1 by omega,pow_succ,mul_assoc]

lemma slope_keep (d : ℕ) (a : Series) : keep d a + euler (keep d a) = keep d (a+euler a) := by
  ext i
  rw [map_add,euler_coeff,keep_coeff,keep_coeff,map_add,euler_coeff]
  split <;> simp

lemma encode_step (r d : ℕ) (a : Series) :
    encode r (d+1) a = push r (d+1) (encode r d a) (coeff (d+1) a) := by
  simp only [encode,push,slope_keep,rev_keep]
  simp only [rev_step,map_add,euler_coeff]
  push_cast
  congr 1
  ring

lemma encode_zero {a : Series} (h0 : constantCoeff a = 1) (r : ℕ) :
    encode r 0 a = start := by
  simp [encode,start,rev,keep_coeff,euler_coeff,h0]

def unitRow (n i : ℕ) : ℤ := if i = n then 1 else 0

lemma unit_word (B : ℤ) (n : ℕ) : word B (n+1) (unitRow n) = B^n := by
  simp [word,unitRow]

lemma unit_pair (n : ℕ) (g : Series) : pairing (n+1) (unitRow n) g = coeff n g := by
  simp [pairing,unitRow]

lemma keep_ld {a : Series} (h0 : constantCoeff a = 1) (d : ℕ) :
    coeff d (ld (keep d a)) = coeff d (ld a) := by
  have hx : X^(d+1) ∣ (a - keep d a) * recip (keep d a) := by
    apply dvd_mul_of_dvd_left
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,keep_coeff,if_pos (by omega),sub_self]
  have he := linear_ld (keep_const d h0) (a := a)
    (fun i hi => by rw [keep_coeff,if_pos hi]) (by omega : d ≤ 2*d+1)
  rw [X_pow_dvd_iff.mp hx d (by omega),mul_zero,add_zero] at he
  exact he.symm

theorem no_direct {r d : ℕ} {F P : Series}
    (s : Feasible F P) (fit : Fits r d d 1) :
    direct r d (encode r d P) (encode r d F) = false := by
  have hw (i : ℕ) (_ : i ≤ d) : |unitRow d i| ≤ 1 := by
    rw [unitRow]
    split <;> simp
  have e := read_bound fit hw (narrow_keep d P) (narrow_keep d F)
    (keep_const d s.p0) (keep_const d s.f0) (s.pk d) (small_keep s.bf d)
  rw [unit_word,unit_pair,map_sub,keep_ld s.p0,keep_ld s.f0,←map_sub] at e
  simp only [direct,encode,e,rad_ok,decide_eq_false_iff_not]
  rintro (h|⟨hk,h⟩)
  · exact not_lt.mpr (s.log d) h
  · exact h (s.primes d hk)

end
end PartitionNine.PF

namespace PartitionNine.PF
open Finset

lemma radius_nonneg (n : ℕ) : 0 ≤ radius n := by
  rw [radius]
  apply sum_nonneg
  intro k _
  rw [partBound]
  split
  · exact mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (one_le_pow₀ (by decide)))
  · exact le_rfl

end PartitionNine.PF

namespace PartitionNine.PF

def fitsB (r d h : ℕ) (W : ℤ) : Bool :=
  decide (d ≤ h ∧ 0 ≤ W ∧ 2*((d:ℤ)+1) ≤ base r ∧
    4 * (((h:ℤ)+1) * scale h W * err d h (height h)) < base r ∧
    2 * size h W < 2^r ∧ ((h:ℤ)+1) * size h W < base r - 1)

lemma fits_of_true {r d h : ℕ} {W : ℤ} (p : fitsB r d h W = true) :
    Fits r d h W := by
  simp only [fitsB,decide_eq_true_eq] at p
  exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩

end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries

def keyP (n j : ℕ) : ℤ := if j%2 = 0 then beta n else -(beta n:ℤ)
def keyF (j : ℕ) : ℤ := if j < 2 then 1 else -1

def prefixP (r : ℕ) : ℕ → ℕ → Prefix
  | 0, _ => start
  | d+1, v => push r (d+1) (prefixP r d (v/4)) (keyP (d+1) (v%4))

def prefixF (r : ℕ) : ℕ → ℕ → Prefix
  | 0, _ => start
  | d+1, v => push r (d+1) (prefixF r d (v/4)) (keyF (v%4))

noncomputable section

def Matches (F P : Series) (d v : ℕ) : Prop :=
  ∀ r : ℕ, encode r d P = prefixP r d v ∧ encode r d F = prefixF r d v

def Block (d v : ℕ) : Prop := ∀ F P, Feasible F P → Matches F P d v → False

lemma extend {F P : Series} {d v : ℕ} (m : Matches F P d v)
    (j : ℕ) (hj : j < 4) (hp : coeff (d+1) P = keyP (d+1) j)
    (hf : coeff (d+1) F = keyF j) :
    Matches F P (d+1) (4*v+j) := by
  intro r
  rw [prefixP,prefixF,encode_step,encode_step r d F,hp,hf,(m r).1,(m r).2,
    show (4*v+j)/4=v by omega,show (4*v+j)%4=j by omega]
  exact ⟨rfl,rfl⟩

lemma splitBlock {d v : ℕ} (hd : d < 219)
    (p : Block (d+1) (4*v))
    (q : beta (d+1) = 1 → Block (d+1) (4*v+1))
    (u : d ≠ 0 → Block (d+1) (4*v+2))
    (t : d ≠ 0 → beta (d+1) = 1 → Block (d+1) (4*v+3)) : Block d v := by
  intro F P s m
  have hp := s.ps (d+1)
  rw [←beta_eq (by omega : d+1 < 220)] at hp
  have hf := s.fs (d+1)
  have hn (g : coeff (d+1) F = -1) : d ≠ 0 := by
    rintro rfl
    have := s.f1
    norm_num at g
    omega
  by_cases e : beta (d+1) = 1
  · rcases hf with f|f <;> rcases hp with h|h
    · exact p F P s (extend m 0 (by decide) h f)
    · exact q e F P s (extend m 1 (by decide) h f)
    · exact u (hn f) F P s (extend m 2 (by decide) h f)
    · exact t (hn f) e F P s (extend m 3 (by decide) h f)
  · have key : coeff (d+1) P = beta (d+1) := by have := beta_le (d+1); omega
    rcases hf with f|f
    · exact p F P s (extend m 0 (by decide) key f)
    · exact u (hn f) F P s (extend m 2 (by decide) key f)

theorem no_pair (h : Block 0 0) {F P : Series} (s : Feasible F P) : False := by
  apply h F P s
  exact fun r => ⟨encode_zero s.p0 r,encode_zero s.f0 r⟩

end
end PartitionNine.PF

namespace PartitionNine.Replay

def base (r : Nat) : Int := 2^(r+1)
def height (h : Nat) : Int := 2^h
def scale (h : Nat) (W : Int) : Int := ((h:Int)+1)*W
def size (h : Nat) (W : Int) : Int := ((h:Int)+1)*(scale h W * height h)

def err (d h : Nat) (C : Int) : Int := (d+h+1 : Int)*((d+h+1 : Int)*C + C)

def nearest (x y : Int) : Int := (2*x+y)/(2*y)

def heads (r m : Nat) : Nat :=
  (2^((r+1)*m)-1) / (2^(r+1)-1) * 2^r

def positive (r m x : Nat) : Nat :=
  let s := x &&& heads r m
  (x &&& (s / 2^r * (2^(r+1)-1))) - s

def magnitude (r m : Nat) (z : Int) : Nat :=
  (2 * (positive r m (z + (heads r m : Int)).toNat : Int) - z).toNat

def centered (r : Nat) (z : Int) : Int := (z + 2^r) % base r - 2^r
def readLD (a b w : Int) : Int := nearest (b*w) a
def readCost (r m mask : Nat) (a u : Int) : Int :=
  ((magnitude r m (nearest u a) &&& mask) % (2^(r+1)-1) : Nat)

structure Prefix where
  val : Int
  slope : Int

def beta (i : Nat) : Nat :=
  if Nat.testBit 0xf93486158e57932106ccec4b15b8f27a9ff006a1623b7f4bc14a360188e89d4fb i then 1 else 0

def oneRadius (n k : Nat) : Int := if n % k = 0 then k * ((2:Int)^(n/k)-1) else 0

def rad (n : Nat) : Int :=
  oneRadius n 2 + (oneRadius n 3 + (oneRadius n 4 + (oneRadius n 5 +
    (oneRadius n 6 + (oneRadius n 7 + (oneRadius n 8 + oneRadius n 9))))))

def push (r n : Nat) (a : Prefix) (x : Int) : Prefix :=
  ⟨a.val * base r + x, a.slope * base r + (n+1:Int) * x⟩

def start : Prefix := ⟨1,1⟩

def direct (r d : Nat) (a b : Prefix) : Bool :=
  let v := (base r)^d
  let x := ((centered r (readLD a.val a.slope v - readLD b.val b.slope v)).natAbs : Int)
  decide (rad d < x ∨ ((d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7) ∧ x ≠ d))

structure Format where
  r : Nat
  top : Nat
  maxBits : Nat

def Format.limit (c : Format) : Int := 32 * 2^c.maxBits

def fitsB (r d h : Nat) (W : Int) : Bool :=
  decide (d ≤ h ∧ 0 ≤ W ∧ 2*((d:Int)+1) ≤ base r ∧
    4 * (((h:Int)+1) * scale h W * err d h (height h)) < base r ∧
    2 * size h W < 2^r ∧ ((h:Int)+1) * size h W < base r - 1)

def keyP (n j : Nat) : Int := if j%2 = 0 then beta n else -(beta n:Int)
def keyF (j : Nat) : Int := if j < 2 then 1 else -1

def prefixP (r : Nat) : Nat → Nat → Prefix
  | 0, _ => start
  | d+1, v => push r (d+1) (prefixP r d (v/4)) (keyP (d+1) (v%4))

def prefixF (r : Nat) : Nat → Nat → Prefix
  | 0, _ => start
  | d+1, v => push r (d+1) (prefixF r d (v/4)) (keyF (v%4))

end PartitionNine.Replay

namespace PartitionNine.Replay
open Finset
noncomputable section

def Prefix.gt (s : Prefix) : PF.Prefix := ⟨s.val, s.slope⟩

lemma heads_eq (r m : ℕ) : heads r m = PF.heads r m := by
  have h (b n : ℕ) : (b+1)^n = (∑ i ∈ range n, (b+1)^i) * b + 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      conv_lhs => lhs; rw [ih]
      rw [ih]
      ring
  have hb : 1 < (2:ℕ)^(r+1) := one_lt_pow₀ (by decide) (by omega)
  have hu := h (2^(r+1)-1) m
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^(r+1))] at hu
  rw [heads,pow_mul,hu,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]
  simp [PF.heads,PF.nword,← mul_sum,mul_comm]

lemma cost_eq (r m z : ℕ) (a u : ℤ) : readCost r m z a u = PF.readCost r m z a u := by
  simp only [readCost, PF.readCost,magnitude,PF.magnitude,positive,PF.positive,heads_eq]
  rfl

lemma direct_eq (r d : ℕ) (a b : Prefix) : direct r d a b = PF.direct r d a.gt b.gt := by
  simp only [direct,PF.direct,Int.natCast_natAbs,Finset.mem_insert,Finset.mem_singleton]
  rfl

lemma preP (r d v : ℕ) : PF.prefixP r d v = (prefixP r d v).gt := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    rw [prefixP,PF.prefixP,ih]
    rfl

lemma preF (r d v : ℕ) : PF.prefixF r d v = (prefixF r d v).gt := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    rw [prefixF,PF.prefixF,ih]
    rfl

end
end PartitionNine.Replay

namespace PartitionNine.Slim
open Replay

def isPrim (n : Nat) : Bool :=
  n%2!=0 && n%3!=0 && n%5!=0 && n%7!=0

def quot (x y : Nat) := (2*x+y)/(2*y)

def mass (r m mask z : Nat) :=
  let h := heads r m
  let x := z+h
  let s := x &&& h
  let p := (x &&& ((s / 2^r) * (2^(r+1)-1))) - s
  ((2*p-z) &&& mask)%(2^(r+1)-1)

def bounded (a : Prefix) : Bool := 0 ≤ a.val && 0 ≤ a.slope

end PartitionNine.Slim

namespace PartitionNine.Slim
open Replay
noncomputable section

lemma radius_zero {j : ℕ} (h : isPrim j = true) : PF.rad j = 0 := by
  simp only [isPrim,Bool.and_eq_true,bne_iff_ne] at h
  have h4 : j % 4 ≠ 0 := by omega
  have h6 : j % 6 ≠ 0 := by omega
  have h8 : j % 8 ≠ 0 := by omega
  have h9 : j % 9 ≠ 0 := by omega
  simp only [PF.rad,PF.oneRadius,if_neg h.1.1.1,if_neg h.1.1.2,if_neg h.1.2,if_neg h.2,
    if_neg h4,if_neg h6,if_neg h8,if_neg h9,add_zero]

lemma shift_cast (r j a : ℕ) : ((a <<< ((r+1)*j) : ℕ) : ℤ) = a * (PF.base r)^j := by
  rw [Nat.shiftLeft_eq,pow_mul]
  simp [PF.base]

end
end PartitionNine.Slim

namespace PartitionNine.Slim
open Replay Finset
noncomputable section

lemma bits_after {d m : ℕ} (hm : d+1 ≤ m) (f : ℕ → ℕ) (B : ℕ) :
    PF.nword B m (fun i => if i ≤ d then 0 else f i) + PF.nword B (d+1) f =
    PF.nword B m f := by
  unfold PF.nword
  induction m,hm using Nat.le_induction with
  | base =>
    have h : (∑ i ∈ range (d+1), (if i ≤ d then 0 else f i) * B^i) = 0 := by
      exact sum_eq_zero (fun i hi => by rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hi)),zero_mul])
    rw [h,zero_add]
  | succ m hm ih =>
    rw [sum_range_succ,sum_range_succ (fun i => f i * B^i) m]
    simp only [if_neg (by omega : ¬m ≤ d)]
    rw [add_right_comm,ih]

lemma geom (B m : ℕ) (h : 1 ≤ B) :
    PF.nword B m (fun _ => 1)*(B-1)+1 = B^m := by
  unfold PF.nword
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,one_mul,add_mul,pow_succ]
    have hz := congrArg (B^m * ·) (Nat.sub_add_cancel h)
    rw [mul_add,mul_one] at hz
    omega

lemma quot_eq (x y : ℕ) : (quot x y : ℤ) = nearest x y := by
  simp [quot,nearest]

lemma mass_eq (r m mask z : ℕ) :
    mass r m mask z = (magnitude r m z &&& mask) % (2^(r+1)-1) := by
  have ht (p : ℕ) : (2 * (p:ℤ) - z).toNat = 2*p-z := by omega
  simp only [mass,magnitude,ht,positive,← Nat.cast_add,Int.toNat_natCast]

lemma cost_eq (r m mask a u : ℕ) :
    (mass r m mask (quot u a) : ℤ) = readCost r m mask a u := by
  rw [mass_eq,quot_eq,readCost]

end
end PartitionNine.Slim

namespace PartitionNine.Slim
open Replay
noncomputable section

lemma costMatch (r m d mask : ℕ) (a : Prefix) (u : ℕ) (ha : bounded a = true) :
    (mass r m mask (quot (u <<< ((r+1)*d)) a.val.toNat) : ℤ) =
    readCost r m mask a.val ((base r)^d * u) := by
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at ha
  rw [Slim.cost_eq,shift_cast,Int.toNat_of_nonneg ha.1,mul_comm (u:ℤ)]
  rfl

end
end PartitionNine.Slim

namespace PartitionNine.PF
open Finset PowerSeries
noncomputable section

def increment (d : ℕ) (a : Series) := (a - keep d a) * recip (keep d a)

lemma inc_dvd (d : ℕ) (a : Series) : X^(d+1) ∣ increment d a := by
  apply dvd_mul_of_dvd_left
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub,keep_coeff,if_pos (by omega),sub_self]

/-- The correction to the linearized logarithmic derivative is itself a derivative.
No division by two in the coefficient ring is needed. -/
theorem second_order {a : Series} (ha : constantCoeff a = 1) (d : ℕ)
    {n : ℕ} (hn : n ≤ 3*d+2) :
    2 * (coeff n (ld a) - coeff n (ld (keep d a)) -
      n * coeff n (increment d a)) = -(n:ℤ) * coeff n (increment d a ^ 2) := by
  let u := increment d a
  have hb := keep_const d ha
  have hd : X^(d+1) ∣ u := inc_dvd d a
  have h0 : constantCoeff u = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    exact (X_pow_dvd_iff.mp hd) 0 (by omega)
  have hc : constantCoeff (1+u) = 1 := by simp [h0]
  have hfac : a = keep d a * (1+u) := by
    unfold u increment
    rw [mul_add,mul_one,mul_left_comm (keep d a),mul_recip hb,mul_one]
    ring
  have eq : ld (1+u) * (1+u) = euler u := by
    rw [ld_mul_self hc]
    simp [euler]
  have hl : X ^ (d+1) ∣ ld (1+u) := by
    rw [ld, show euler (1+u) = euler u by simp [euler]]
    exact dvd_mul_of_dvd_left (euler_divisible hd) _
  have hz := mul_dvd_mul hl (mul_dvd_mul hd hd)
  rw [←pow_add,←pow_add,X_pow_dvd_iff] at hz
  have id : (2:Series) * (ld (1+u) - euler u) + euler (u^2) =
      2*(ld (1+u)*(u*u)) := by
    rw [sq,euler_mul,←eq]
    ring
  have h := congrArg (coeff n) id
  rw [two_mul,two_mul,map_add,map_add,map_add,map_sub,hz n (by omega),euler_coeff] at h
  have he : coeff n (ld a) = coeff n (ld (keep d a)) + coeff n (ld (1+u)) := by
    conv_lhs => rw [hfac,ld_mul hb hc,map_add]
  rw [he,add_sub_cancel_left]
  change 2 * (coeff n (ld (1+u)) - n * coeff n u) = -(n:ℤ) * coeff n (u^2)
  rw [euler_coeff] at h
  linear_combination h

end
end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset
noncomputable section

def ctr (b : ℕ → ℤ) (d t : ℕ) : ℤ :=
  if t % 2 = 0 then b (d+1+t/2) else 0

def off (b : ℕ → ℤ) (d t : ℕ) : ℤ :=
  ∑ i ∈ range (t+1), if i = t-i then 0 else b (d+1+i)*b (d+1+(t-i))

lemma square_tail {a : Series} {b : ℕ → ℤ}
    (hb : ∀ i, coeff i a = b i ∨ coeff i a = -b i)
    (hc : ∀ i, b i = 0 ∨ b i = 1) (d : ℕ)
    (z : Series) (hz : a - keep d a = X^(d+1) * z) (t : ℕ) :
    |coeff t (z^2) - ctr b d t| ≤ off b d t := by
  have H (j : ℕ) : coeff j z = coeff (d+1+j) a := by
    have h := congrArg (coeff (d+1+j)) hz
    rw [map_sub,keep_coeff,if_neg (by omega),sub_zero,add_comm (d+1),coeff_X_pow_mul,add_comm j] at h
    exact h.symm
  have eq : ctr b d t = ∑ i ∈ range (t+1), if i = t-i then b (d+1+i) else 0 := by
    unfold ctr
    split
    · rename_i he
      rw [sum_eq_single_of_mem (t/2) (mem_range.mpr (by omega)), if_pos (by omega)]
      intro i hi hne
      rw [mem_range] at hi
      exact if_neg (by omega)
    · rename_i he
      symm
      refine sum_eq_zero (fun i hi => ?_)
      rw [mem_range] at hi
      exact if_neg (by omega)
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,eq,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  simp only [H]
  split
  · rename_i e
    have he : t-i = i := e.symm
    rw [he]
    rcases hb (d+1+i) with h|h <;> rcases hc (d+1+i) with hc'|hc' <;> simp [h,hc']
  · rw [sub_zero,abs_mul]
    have h (j : ℕ) : |coeff j a| = b j := by
      rcases hb j with e|e <;> rcases hc j with p|p <;> simp [e,p]
    rw [h,h]

def bias (inv : ℕ → ℤ) (b : ℕ → ℤ) (d t : ℕ) :=
  ∑ i ∈ range (t+1), ctr b d i * inv (t-i)

def spanErr (inv : ℕ → ℤ) (b : ℕ → ℤ) (d t : ℕ) :=
  ∑ i ∈ range (t+1), off b d i * |inv (t-i)|

def invSquare (a : Series) (d i : ℕ) := coeff i ((recip (keep d a))^2)

lemma square_range {a : Series} {b : ℕ → ℤ}
    (hb : ∀ i, coeff i a = b i ∨ coeff i a = -b i)
    (hc : ∀ i, b i = 0 ∨ b i = 1) (d t : ℕ) :
    |coeff (2*(d+1)+t) ((increment d a)^2) - bias (invSquare a d) b d t| ≤
    spanErr (invSquare a d) b d t := by
  have hd : X^(d+1) ∣ a - keep d a := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,keep_coeff,if_pos (by omega),sub_self]
  obtain ⟨z,hz⟩ := hd
  have hz2 : (increment d a)^2 = (z^2 * (recip (keep d a))^2) * X^(2*(d+1)) := by
    rw [increment,hz,Nat.mul_comm 2,pow_mul]
    ring
  rw [hz2,add_comm (2*(d+1)),coeff_mul_X_pow,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,bias,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  change |coeff i (z^2) * invSquare a d (t-i) - _| ≤ _
  rw [←sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (square_tail hb hc d z hz i) (abs_nonneg _)

end
end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset
noncomputable section

def correction (d : ℕ) (b g : ℕ → ℤ) (i : ℕ) : ℤ :=
  if 2*(d+1) ≤ i then bias g b d (i-2*(d+1)) else 0

def uncertainty (d : ℕ) (b g : ℕ → ℤ) (i : ℕ) : ℤ :=
  if 2*(d+1) ≤ i then spanErr g b d (i-2*(d+1)) else 0

lemma apply_bounds {a : Series} (ha : constantCoeff a = 1) {b : ℕ → ℤ}
    (hb : ∀ i, coeff i a = b i ∨ coeff i a = -b i)
    (hc : ∀ i, b i = 0 ∨ b i = 1) {d i : ℕ} (hi : i ≤ 3*d+2) :
    |2 * (coeff i (ld (keep d a)) + i * coeff i (increment d a) - coeff i (ld a)) -
      i * correction d b (invSquare a d) i| ≤ i * uncertainty d b (invSquare a d) i := by
  have hx := second_order ha d hi
  have hh : 2 * (coeff i (ld (keep d a)) + i * coeff i (increment d a) - coeff i (ld a)) =
      (i:ℤ) * coeff i ((increment d a)^2) := by
    linear_combination -hx
  rw [hh,←mul_sub,abs_mul,Int.abs_natCast]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg i)
  unfold correction uncertainty
  split
  · rename_i hp
    have h := square_range hb hc d (i-2*(d+1))
    rw [Nat.add_sub_of_le hp] at h
    exact h
  · rename_i hn
    have hz := pow_dvd_pow_of_dvd (inc_dvd d a) 2
    rw [← pow_mul,Nat.mul_comm (d+1),X_pow_dvd_iff] at hz
    simp [hz i (by omega)]

def amend (d : ℕ) (p f : ℕ → ℤ) (i : ℕ) : ℤ :=
  correction d parityBound p i - correction d (fun _ => 1) f i

def allowance (d : ℕ) (p f : ℕ → ℤ) (i : ℕ) : ℤ :=
  uncertainty d parityBound p i + uncertainty d (fun _ => 1) f i

def residual (P F : Series) (d i : ℕ) :=
  2 * (coeff i (ld (keep d P) - ld (keep d F)) +
    i * coeff i (increment d P) - i * coeff i (increment d F)) -
      (i:ℤ) * amend d (invSquare P d) (invSquare F d) i

lemma residue {P F : Series} (s : Feasible F P) {d i : ℕ} (hi : i ≤ 3*d+2) :
    |residual P F d i| ≤ 2*radius i + i * allowance d (invSquare P d) (invSquare F d) i := by
  have hp := apply_bounds s.p0 s.ps (fun i => by unfold parityBound; split <;> simp) hi
  have hf := apply_bounds s.f0 (b := fun _ => 1) s.fs (fun i => Or.inr rfl) hi
  let e (a : Series) (b : ℕ → ℤ) :=
    2 * (coeff i (ld (keep d a)) + i * coeff i (increment d a) - coeff i (ld a)) -
      (i:ℤ) * correction d b (invSquare a d) i
  have hx : residual P F d i =
      2 * coeff i (ld P - ld F) + (e P parityBound - e F (fun _ => 1)) := by
    simp only [residual,amend,e,map_sub]
    ring
  rw [hx,allowance,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans (add_le_add hp hf)))
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
  exact mul_le_mul_of_nonneg_left (s.log i) (by decide)

def pairingShift (m d : ℕ) (p f w : ℕ → ℤ) :=
  ∑ i ∈ range m, w i * (i:ℤ) * amend d p f i

def pairingSlack (m d : ℕ) (p f w : ℕ → ℤ) :=
  ∑ i ∈ range m, |w i| * (2 * radius i + i * allowance d p f i)

lemma extended_bound {m d : ℕ} (hm : m ≤ 3*d+3) (w : ℕ → ℤ)
    {F P : Series} (s : Feasible F P) :
    |2 * pairing m w (ld (keep d P) - ld (keep d F)) -
      pairingShift m d (invSquare P d) (invSquare F d) w| ≤
    pairingSlack m d (invSquare P d) (invSquare F d) w +
     2 * (tailCost m d parityBound w (keep d P) + tailCost m d (fun _ => 1) w (keep d F)) := by
  let E (a : Series) := pairing m (fun i => w i*i) (increment d a)
  have hr : |∑ i ∈ range m, w i * residual P F d i| ≤
      pairingSlack m d (invSquare P d) (invSquare F d) w := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [abs_mul]
    rw [mem_range] at hi
    exact mul_le_mul_of_nonneg_left (residue s (by omega)) (abs_nonneg _)
  have he : 2 * pairing m w (ld (keep d P) - ld (keep d F)) -
      pairingShift m d (invSquare P d) (invSquare F d) w =
      (∑ i ∈ range m, w i * residual P F d i) + 2*(E F - E P) := by
    simp only [E,pairing,pairingShift,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [residual]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add hr ?_)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (keep_le (d:=d) (m:=m) s.bp w) (keep_le (b := fun _ => 1) s.bf w))) (by decide)

end
end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset

def shorten : ℕ → ℤ → ℤ
  | 0,x => x
  | l+1,x => shorten l ((x+1)/4)

def early (n : ℕ) (x : ℤ) (i : ℕ) := (shorten (n-i) x + 1) % 4 - 1

def accumulate (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => accumulate f i + f i

def inverseAt (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0,_ => 0
  | l+1,n => (if n = 0 then 1 else 0) -
    accumulate (fun i => inverseAt a l i * a (n-i)) n

def seedSq (n : ℕ) (x : ℤ) (i : ℕ) :=
  let r := inverseAt (early n x) (i+1)
  accumulate (fun j => r j * r (i-j)) (i+1)

lemma read_early {a : Series} (ha : ∀ i, |coeff i a| ≤ 1) {n i : ℕ} (hi : i ≤ n) :
    early n (encode 1 n a).val i = coeff i a := by
  simp only [encode,rev_keep,show base 1 = 4 by decide,early]
  have hpart : shorten (n-i) (rev 4 n a) = rev 4 i a := by
    induction n, hi using Nat.le_induction with
    | base => simp [shorten]
    | succ n hn ih =>
      rw [Nat.succ_sub hn,shorten,rev_step]
      have e := abs_le.mp (ha (n+1))
      rw [show (rev 4 n a*4 + coeff (n+1) a + 1) / 4 = rev 4 n a by omega]
      exact ih
  rw [hpart]
  have e := abs_le.mp (ha i)
  cases i with
  | zero =>
    have hx : rev 4 0 a = coeff 0 a := by simp [rev]
    rw [hx]
    omega
  | succ i =>
    rw [rev_step]
    omega

lemma accumulate_ok (f : ℕ → ℤ) (k : ℕ) :
    accumulate f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate,ih,sum_range_succ]

lemma inverse_eq {a : Series} (ha : constantCoeff a = 1)
    {v : ℕ → ℤ} {l n : ℕ} (hn : n < l) (hv : ∀ i ≤ n, v i = coeff i a) :
    inverseAt v l n = coeff n (recip a) := by
  induction l generalizing n with
  | zero => omega
  | succ l ih =>
    have h := congrArg (coeff n) (mul_recip ha)
    rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (recip a) * coeff j a), sum_range_succ, Nat.sub_self,
      coeff_zero_eq_constantCoeff,ha,mul_one,coeff_one] at h
    have e : accumulate (fun i => inverseAt v l i * v (n-i)) n =
        ∑ i ∈ range n, coeff i (recip a) * coeff (n-i) a := by
      rw [accumulate_ok]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [ih (by omega) (fun j hj => hv j (by omega)),hv (n-i) (by omega)]
    rw [inverseAt,e]
    linear_combination -h

lemma seedSq_ok {a : Series} (ha : constantCoeff a = 1) (hb : ∀ i, |coeff i a| ≤ 1)
    {n d i : ℕ} (hn : i ≤ n) (hd : i ≤ d) :
    seedSq n (encode 1 n a).val i = invSquare a d i := by
  have h (j : ℕ) (hj : j ≤ i) :
      inverseAt (early n (encode 1 n a).val) (i+1) j = coeff j (recip (keep d a)) := by
    apply inverse_eq (keep_const d ha) (by omega)
    intro l hl
    rw [read_early hb (by omega),keep_coeff,if_pos (by omega)]
  unfold seedSq invSquare
  rw [accumulate_ok,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [h _ (by omega),h _ (by omega)]

end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries Finset

structure Quad where
  w : ℤ
  u : ℤ
  shift : ℤ
  cost : ℤ

def qzero : Quad := ⟨0,0,0,0⟩

def qadd (a b : Quad) : Quad := ⟨a.w + b.w,a.u + b.u,a.shift + b.shift,a.cost + b.cost⟩

def qitem (r j : ℕ) (x bias slack : ℤ) : Quad :=
  let v := x * (base r)^j
  ⟨v, v*j,x*j*bias,|x| * (j*slack)⟩

def qreject (r d h maskP maskF : ℕ) (a b : Prefix) (t : Quad) : Bool :=
  let x := centered r (readLD a.val a.slope t.w - readLD b.val b.slope t.w)
  let u := (base r)^d * t.u
  let ca := readCost r (h+1) maskP a.val u
  let cb := readCost r (h+1) maskF b.val u
  decide (t.cost + 2 * (ca + cb) < |2 * x - t.shift|)

noncomputable section

def isQuad (r d h : ℕ) (P F : Series) (W : ℤ) (t : Quad) : Prop :=
  let p := invSquare P d
  let f := invSquare F d
  ∃ w : ℕ → ℤ, (∀ i ≤ h, |w i| ≤ W) ∧ t.w = word (base r) (h+1) w ∧
    t.u = word (base r) (h+1) (fun i => w i*i) ∧
    t.shift = pairingShift (h+1) d p f w ∧ pairingSlack (h+1) d p f w ≤ t.cost

lemma isQuad.up {r d h : ℕ} {P F : Series} {V W : ℤ} {t : Quad}
    (hc : isQuad r d h P F V t) (hl : V ≤ W) : isQuad r d h P F W t := by
  obtain ⟨w,hw,rst⟩ := hc
  exact ⟨w, fun i hi => (hw i hi).trans hl,rst⟩

lemma qzero_ok (r d h : ℕ) (P F : Series) : isQuad r d h P F 0 qzero := by
  refine ⟨fun _ => 0,?_⟩
  simp [qzero,word,pairingShift,pairingSlack]

lemma qitem_ok {d h j : ℕ} {P F : Series} {z c : ℤ}
    (hj : j ≤ h) (hr : radius j = 0) (s : z = amend d (invSquare P d) (invSquare F d) j)
    (e : c = allowance d (invSquare P d) (invSquare F d) j) (r : ℕ) (x : ℤ) :
    isQuad r d h P F |x| (qitem r j x z c) := by
  refine ⟨fun i => if i = j then x else 0,?_,?_,?_,?_,?_⟩
  · intro i _
    dsimp only
    split
    · exact le_rfl
    · simp
  · simp [word,ite_mul,hj,qitem]
  · simp [word,ite_mul,hj,qitem,mul_right_comm]
  · simp [pairingShift,ite_mul,hj,qitem,s]
  · simp [pairingSlack,apply_ite,ite_mul,hj,qitem,e,hr]

lemma allowance_pos (d i : ℕ) (p f : ℕ → ℤ) : 0 ≤ allowance d p f i := by
  have hs (g b : ℕ → ℤ) (hb : ∀ j, 0 ≤ b j) : 0 ≤ uncertainty d b g i := by
    unfold uncertainty
    split
    · apply sum_nonneg
      intro j _
      refine mul_nonneg ?_ (abs_nonneg _)
      apply sum_nonneg
      intro k _
      split
      · exact le_rfl
      · exact mul_nonneg (hb _) (hb _)
    exact le_rfl
  exact add_nonneg (hs p _ (by intro; unfold parityBound; split <;> simp)) (hs f _ (by simp))

lemma isQuad.add {r d h : ℕ} {P F : Series} {V W : ℤ} {a b : Quad}
    (ha : isQuad r d h P F V a) (hb : isQuad r d h P F W b) :
    isQuad r d h P F (V+W) (qadd a b) := by
  obtain ⟨u,hu,ua,ub,uc,ud⟩ := ha
  obtain ⟨v,hv,va,vb,vc,vd⟩ := hb
  refine ⟨fun i => u i + v i,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (abs_add_le _ _).trans (add_le_add (hu i hi) (hv i hi))
  · simp only [qadd,ua,va,word,add_mul,sum_add_distrib]
  · simp only [qadd,ub,vb,word,add_mul,sum_add_distrib]
  · simp only [qadd,uc,vc,pairingShift,add_mul,sum_add_distrib]
  · refine le_trans ?_ (add_le_add ud vd)
    rw [pairingSlack,pairingSlack,pairingSlack,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (add_nonneg
      (mul_nonneg (by decide) (radius_nonneg i))
      (mul_nonneg (Int.natCast_nonneg i) (allowance_pos _ _ _ _)))

theorem no_quad {r d h : ℕ} {F P : Series} {W : ℤ} {t : Quad}
    (s : Feasible F P) (fit : Fits r d h W) (hh : h ≤ 3*d+2)
    (ht : isQuad r d h P F W t) :
    qreject r d h (selector (2^(r+1)) (h+1) (outBits d))
      (selector (2^(r+1)) (h+1) (firstBits d)) (encode r d P) (encode r d F) t = false := by
  obtain ⟨w,hw,tw,tu,ts,tc⟩ := ht
  have hp := narrow_keep d P
  have hf := narrow_keep d F
  have hp0 := keep_const d s.p0
  have hf0 := keep_const d s.f0
  have hfp := s.pk d
  have hff := small_keep s.bf d
  have realBound := extended_bound (m := h+1) (d := d) (by omega) w s
  have op : ∀ i, (outBits d i : ℤ) = if i ≤ d then 0 else parityBound i := by
    intro i
    simp only [outBits,parityBound]
    split_ifs <;> simp
  have ofi : ∀ i, (firstBits d i : ℤ) = if i ≤ d then 0 else 1 := by
    intro i
    simp [firstBits,apply_ite]
  simp only [qreject,encode,tw,tu,ts,decide_eq_false_iff_not,not_lt]
  rw [read_bound fit hw hp hf hp0 hf0 hfp hff,
    read_cost fit hw hp hp0 hfp (fun i _ => outBits_ok d i),
    read_cost fit hw hf hf0 hff (fun i _ => firstBits_ok d i)]
  simp only [op,ofi]
  exact realBound.trans (add_le_add_left tc _)

end
end PartitionNine.PF

namespace PartitionNine.Jet
open Replay

def accumulate (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => accumulate f i + f i

def ctr (b : Nat → Int) (d t : Nat) :=
  if t % 2 = 0 then b (d+1+t/2) else 0

def off (b : Nat → Int) (d t : Nat) :=
  accumulate (fun i => if i = t-i then 0 else b (d+1+i)*b (d+1+(t-i))) (t+1)

def bias (g : Nat → Int) (b : Nat → Int) (d t : Nat) :=
  accumulate (fun i => ctr b d i * g (t-i)) (t+1)

def spanErr (g : Nat → Int) (b : Nat → Int) (d t : Nat) :=
  accumulate (fun i => off b d i * ((g (t-i)).natAbs : Int)) (t+1)

abbrev Scores := Nat → Nat → Int × Int

def total (p f : Nat → Int) (d i : Nat) : Int × Int :=
  if 2*(d+1) ≤ i then
    let t := i-2*(d+1)
    let y := fun j => (beta j : Int)
    (bias p y d t - bias f (fun _ => 1) d t,spanErr p y d t + spanErr f (fun _ => 1) d t)
  else (0,0)

end PartitionNine.Jet

namespace PartitionNine.PF
open PowerSeries Finset
noncomputable section

def bits24 : ℕ := 87

lemma full24 {d : ℕ} (h : d ≤ 38) : Fits bits24 d d 1 := by
  have tab : (List.range 39).all (fun i => fitsB bits24 i i 1) = true := by decide +kernel
  exact fits_of_true (List.all_eq_true.mp tab d (List.mem_range.mpr (by omega)))

lemma lower_ld {a : Series} (h0 : constantCoeff a = 1) {d j : ℕ} (h : j ≤ d) :
    coeff j (ld (keep d a)) = coeff j (ld a) := by
  have hx : X^(d+1) ∣ (a - keep d a) * recip (keep d a) := by
    apply dvd_mul_of_dvd_left
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,keep_coeff,if_pos (by omega),sub_self]
  have he := linear_ld (keep_const d h0) (a := a)
    (fun i hi => by rw [keep_coeff,if_pos hi]) (by omega : j ≤ 2*d+1)
  rw [X_pow_dvd_iff.mp hx j (by omega),mul_zero,add_zero] at he
  exact he.symm

def cdiff (a b : Prefix) (j : ℕ) :=
  let w := (base bits24)^j
  centered bits24 (readLD a.val a.slope w - readLD b.val b.slope w)

lemma cdiff_ok {A B : Series} {d j : ℕ} (hd : d ≤ 38) (hj : j ≤ d)
    (ha : constantCoeff A = 1) (hb : constantCoeff B = 1)
    (aa : ∀ i, |coeff i A| ≤ 1) (bb : ∀ i, |coeff i B| ≤ 1) :
    cdiff (encode bits24 d A) (encode bits24 d B) j = coeff j (ld A - ld B) := by
  have hw (i : ℕ) (_ : i ≤ d) : |unitRow j i| ≤ 1 := by
    rw [unitRow]
    split <;> simp
  have e := read_bound (full24 hd) hw (narrow_keep d A) (narrow_keep d B)
    (keep_const d ha) (keep_const d hb) (small_keep aa d) (small_keep bb d)
  have hw1 : word (base bits24) (d+1) (unitRow j) = (base bits24)^j := by
    simp [word,unitRow,hj]
  have hw2 (g : Series) : pairing (d+1) (unitRow j) g = coeff j g := by
    simp [pairing,unitRow,hj]
  rw [hw1,hw2,map_sub,lower_ld ha hj,lower_ld hb hj,←map_sub] at e
  exact e

def alone (i : ℕ) (a : Prefix) :=
  let v := (base bits24)^i
  cdiff a ⟨v,v⟩ i

lemma alone_ok {A : Series} {i : ℕ} (hi : i ≤ 38)
    (ha : constantCoeff A = 1) (aa : ∀ k, |coeff k A| ≤ 1) :
    alone i (encode bits24 i A) = coeff i (ld A) := by
  have h1 (k : ℕ) : |coeff k (1 : Series)| ≤ 1 := by rw [coeff_one]; split <;> simp
  have z (t : ℕ) : encode bits24 t 1 = ⟨base bits24^t, base bits24^t⟩ := by
    induction t with
    | zero => rw [encode_zero (by simp)]; simp [start]
    | succ t ih =>
      rw [encode_step,ih,coeff_one]
      simp [push,pow_succ]
  have h := cdiff_ok hi le_rfl ha (by simp : constantCoeff (1 : Series) = 1) aa h1
  rw [z,show ld 1 = 0 by simp [ld,euler],sub_zero] at h
  exact h

end
end PartitionNine.PF

namespace PartitionNine.PF
open Finset PowerSeries
noncomputable section

def oddRest := ((Icc 2 9 : Finset ℕ).erase 2).erase 4

def topRest (i k : ℕ) : ℤ :=
  if i = k then k else partBound (2*i) k

lemma sharp_two {e : ℕ → ℤ} (he : ∀ j, e j = 1 ∨ e j = -1) (h0 : e 0 = 1) :
    coeff 2 (ld (mk e)) ≤ 1 := by
  have h : constantCoeff (mk e) = 1 := by simpa [←coeff_zero_eq_constantCoeff] using h0
  have z : coeff 0 (ld (mk e)) = 0 := by simp [ld,euler]
  rw [recurrence h,Finset.sum_range_succ,Finset.sum_range_one,z,coeff_one_ld h]
  simp only [coeff_mk]
  rcases he 1 with a|a <;> rcases he 2 with b|b <;> norm_num [a,b]

lemma sharp_bound {k i : ℕ} {e : ℕ → ℤ} (he : ∀ j, e j = 1 ∨ e j = -1)
    (h0 : e 0 = 1) (hk : k ≠ 0) :
    coeff (2*i) (ld (signedFactor k e)) ≤ topRest i k := by
  rw [topRest]
  split
  · subst i
    rw [row_coeff e h0 hk,if_pos (dvd_mul_left k 2),Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk)]
    simpa using mul_le_mul_of_nonneg_left (sharp_two he h0) (Int.natCast_nonneg k)
  exact (le_abs_self _).trans (row_bound e he h0 hk _)

def bottom24 (i : ℕ) : ℤ := ∑ k ∈ oddRest, partBound (2*i) k
def top24 (i : ℕ) : ℤ := ∑ k ∈ oddRest, topRest i k

def between24 (i : ℕ) (x : ℤ) : Bool := decide (-bottom24 i ≤ x ∧ x ≤ top24 i)

theorem projected24 {a : ℕ → ℕ → ℤ} (he : ∀ k j, a k j = 1 ∨ a k j = -1)
    (h0 : ∀ k, a k 0 = 1) (i : ℕ) :
    between24 i (coeff (2*i) (ld (product a) - ld (mk (a 1))) -
      2 * coeff i (ld (mk (a 2))) -
      (if i%2 = 0 then 4 * coeff (i/2) (ld (mk (a 4))) else 0)) = true := by
  have sh : (Icc 2 9 : Finset ℕ) = insert 2 (insert 4 oddRest) := by
    unfold oddRest
    decide
  have c : 4 ∣ 2*i ↔ i%2 = 0 := by omega
  rw [projection a h0,map_sum,sh,
    sum_insert (by unfold oddRest; decide : 2 ∉ insert 4 oddRest),
    sum_insert (by unfold oddRest; decide : 4 ∉ oddRest),
    row_coeff _ (h0 2) (by decide : 2 ≠ 0),if_pos (dvd_mul_right 2 i),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    row_coeff _ (h0 4) (by decide : 4 ≠ 0),if_congr c rfl rfl,
    show 2*i/4 = i/2 by omega]
  norm_num only [Nat.cast_ofNat]
  rw [add_sub_cancel_left,add_sub_cancel_left,between24,decide_eq_true_eq]
  have hn (k : ℕ) (hk : k ∈ oddRest) : k ≠ 0 := by
    simp [oddRest] at hk
    omega
  constructor
  · rw [bottom24,←sum_neg_distrib]
    exact sum_le_sum fun k hk => (abs_le.mp (row_bound _ (he k) (h0 k) (hn k hk) (2*i))).1
  exact sum_le_sum fun k hk => sharp_bound (he k) (h0 k) (hn k hk)

end
end PartitionNine.PF

namespace PartitionNine.PF
open PowerSeries
noncomputable section

lemma alone_e {e : ℕ → ℤ} (he : ∀ j, e j = 1 ∨ e j = -1) (hc : e 0 = 1) {i : ℕ}
    (hi : i ≤ 38) : alone i (encode bits24 i (mk e)) = coeff i (ld (mk e)) := by
  apply alone_ok hi
  · simpa [←coeff_zero_eq_constantCoeff] using hc
  intro k
  rw [coeff_mk]
  rcases he k with h|h <;> simp [h]

end
end PartitionNine.PF
namespace PartitionNine.PF.Extra
noncomputable section

def bot (i : Nat) := Nat.land (Nat.shiftRight 0x31fe000000780df200690000038f0000004b010200180015003f000f0008000f000000000000 (Nat.mul 16 i)) 65535
def totalR (i : Nat) := Nat.land (Nat.shiftRight 0x63fc000000f01be400d20000071e0000009601f20020001c0072001400100018000000000000 (Nat.mul 16 i)) 65535

def mag (i v w : Nat) :=
  Nat.land (Nat.div (Nat.add (Nat.shiftLeft w (Nat.mul 88 i)) (Nat.div v 2)) v) 309485009821345068724781055

def live (i x y z : Nat) :=
  Nat.ble (Nat.land (Nat.sub (Nat.add (Nat.add 2475880078570760549798248448 x) (bot i))
    (Nat.add (Nat.mul 2 y) (Nat.mul 4 z))) 309485009821345068724781055) (totalR i)

def next24 (f : Nat → Nat → Bool) (i a b : Nat) :=
  let x := Nat.shiftLeft a 88
  let y := Nat.shiftLeft b 88
  f (Nat.add x 1) (Nat.add y (Nat.add i 1)) || f (Nat.sub x 1) (Nat.sub y (Nat.add i 1))

def route (w : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_,_ => true
  | t+1,m,a,b,u,v =>
    let i := Nat.add m 1
    next24 (fun g h =>
      let part := fun p q z => live i (w i) (mag i g h) z && route w t i g h p q
      if Nat.beq (Nat.mod i 2) 0 then
        let j := Nat.div i 2
        next24 (fun p q => part p q (mag j p q)) j u v
      else part u v 0) i a b

def screen (d p dp f df : Nat) :=
  route (fun i => Nat.sub (Nat.add 309485009821345068724781056 (mag (Nat.mul 2 i) p dp))
    (mag (Nat.mul 2 i) f df)) (Nat.div d 2) 0 1 1 1 1

end
end PartitionNine.PF.Extra

namespace PartitionNine.Jet.Harbor
open Replay
noncomputable section
def beta (i : Nat) := (Nat.mod ((Nat.shiftRight 0xf93486158e57932106ccec4b15b8f27a9ff006a1623b7f4bc14a360188e89d4fb i)) 2)
def round (x y : Nat) := (Nat.div ((Nat.add x (Nat.div y 2))) y)
def betaPack (r n : Nat) := Nat.rec (motive := fun _ => Nat) 1 (fun j t =>
  let i := Nat.add j 1
  Nat.add t (Nat.shiftLeft (beta i) (Nat.mul r i))) n
def unit (r : Nat) := (Nat.shiftLeft 1 r)
def low (r : Nat) := (Nat.sub (unit r) 1)
def half (r : Nat) := (unit (Nat.sub r 1))
def repeat1 (s m : Nat) := (Nat.div (low (Nat.mul s m)) (low s))
def pad (r m : Nat) := (Nat.shiftLeft (repeat1 r m) ((Nat.sub r 1)))
def rdiv (x j : Nat) := (Nat.div ((Nat.add ((Nat.shiftRight ((Nat.mul x 2)) j)) 1)) 2)
def swapLanes (r n : Nat) (l x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) x (fun b v =>
     let t := Nat.shiftLeft r b
     let mask := Nat.div (low (Nat.mul r n)) (Nat.add (unit t) 1)
     Nat.add (Nat.shiftLeft (Nat.land v mask) t) (Nat.land (Nat.shiftRight v t) mask)) l

def flips (r w x : Nat) :=
  let l := if w≤16 then 4 else if w≤32 then 5 else if w≤64 then 6 else 7
  let n := (unit l)
  let y := (swapLanes r n l (Nat.add x (pad r n)))
  (rdiv (Nat.sub (Nat.add y ((half (Nat.mul r n)))) (pad r n)) (Nat.mul r ((Nat.sub n w))))

def last (d : Nat) := 2*d+11
def allRows (i : Nat) := Nat.land (Nat.shiftRight 0xe9e5e3dfddd3d1c7c5c1bfbbb5b3ada9a7a39d97958f8b89837f79716d6b67656159534f4947433d3b352f2b29251f1d1713110d0b01 (Nat.mul i 8)) 255
def countP (d : Nat) := Nat.land (Nat.shiftRight 0x1965a69b69965a69a6586175975965955155545144d349249249349145245140f3d03d03cf3ce38f3ce38d30d30b2cb2cc30b2cc2cb28a28a24a2492481c82071c81c81c61861871851451040c2082 (Nat.mul d 6)) 63
def startP (d : Nat) := Nat.land (Nat.shiftRight 0x186175d65965955555555555545145145134d34d249249249145041040f3cf3cf3ce38d34d34d34c30c30c30b2cb2ca2892492482082082071c61861861851451441030c30c2081041041041041040 (Nat.mul d 6)) 63
def colRows (d m : Nat) :=
  let a := Nat.sub (Nat.add (startP d) m) 1
  Nat.rec (motive := fun _ => List Nat) [] (fun j t => allRows (Nat.sub a j)::t) m
def which (d : Nat) := colRows d (countP d)

structure Plan where
  r : Nat
  w : Nat
  s : Nat
  m : Nat
  y : Nat
  allPad : Nat
  rep : Nat
  rows : List Nat
  gap : Nat
  bot : Nat
  high : Nat
  score : Nat → Int × Int

def makePlan (r d : Nat) (k : Nat → Int × Int) :=
  let rs := which d
  let w := d+11
  let s := r * (2*w)
  let y := List.rec (motive := fun _ => Nat) 0 (fun i _ z =>
    Nat.add (unit (Nat.mul r (Nat.sub i (Nat.add d 1)))) (Nat.shiftLeft z s)) rs
  (⟨r,w,s,rs.length,y,pad r (2*w*rs.length),repeat1 s rs.length,
    rs,r*(rs.length+1),d+1,last d,k⟩ : Plan)

def scaleUp (h : Plan) (x : Nat) :=
  let a := h.rep
  let b := h.r
  let lo := fun t => Nat.mul a (low (Nat.mul b t))
  let t := fun j => Nat.sub x (Nat.land x (lo j))
  let y := Nat.add (t 2) (Nat.mul 2 (t 7))
  if h.w ≤ 26 then Nat.add x y
  else Nat.add (Nat.add x y) (Nat.mul 4 (t 26))

def gramPart (h : Plan) (a mask : Nat) :=
  let r := h.r
  let t := Nat.mul r (Nat.sub h.w 1)
  let i := round (unit (Nat.mul r (h.high-1))) a
  let j := flips r h.w i
  let x := scaleUp h (Nat.land (Nat.shiftRight (Nat.add (Nat.mul h.y i) h.allPad) t) (Nat.mul mask (low r)))
  let z := Nat.mul h.m h.s
  let v := Nat.sub (Nat.mul r h.w) 1
  let w := scaleUp h (Nat.shiftLeft mask (Nat.sub r 1))
  let l := Nat.sub (Nat.add (unit z) x) w
  Nat.sub (Nat.add (Nat.add (Nat.mul l j) (unit (Nat.add z v))) (unit z))
    (Nat.add (Nat.shiftLeft j z) (Nat.shiftLeft l v))

def diag (h : Plan) : List Nat → Nat
  | [] => 0
  | u::rs =>
    let y := (h.score u).2.toNat / 2
    12*y*y + (diag h rs <<< (h.r+h.gap))

def pickG (h : Plan) (big mat : Nat) (rs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun u _ tail =>
    let r := h.r
    let z := Nat.land (Nat.shiftRight mat (Nat.mul r (Nat.sub u h.bot))) (Nat.mul h.rep (low r))
    Nat.add z (Nat.shiftLeft tail big)) rs

def shrink (s t len x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i y =>
    let a := Nat.mod (Nat.shiftRight x (Nat.mul s i)) (unit t)
    Nat.add y (Nat.shiftLeft a (Nat.mul t i))) len

def delta (x y : Nat) := Nat.add (Nat.sub x y) (Nat.sub y x)

def massQ (r n mask z : Nat) :=
  let h := pad r n
  let x := Nat.add z h
  let s := Nat.land x h
  let p := Nat.sub (Nat.land x (Nat.mul (Nat.shiftRight s (r-1)) (low r))) s
  Nat.mod (Nat.land (Nat.sub (Nat.mul p 2) z) mask) (low r)

structure Lump where
  w : Nat
  u : Nat
  plus : Nat
  minus : Nat
  cost : Nat

def lump0 : Lump := ⟨0,0,0,0,0⟩

def fromUnit (score : Nat → Int × Int) (r j : Nat) : Lump :=
  let c := score j
  ⟨unit (Nat.mul r j), Nat.shiftLeft j (Nat.mul r j),
    Nat.mul j c.1.toNat,Nat.mul j (-c.1).toNat,Nat.mul j c.2.toNat⟩

def grown (u : Lump) (t a : Nat) (v : Lump) : Lump :=
  let m := delta t a
  ⟨Nat.add (Nat.mul t u.w) v.w,Nat.add (Nat.mul t u.u) v.u,
    Nat.add (Nat.mul t u.plus) v.plus,Nat.add (Nat.mul t u.minus) v.minus,
    Nat.add (Nat.mul m u.cost) v.cost⟩

def modgap (r a b : Nat) :=
  let t := Nat.land (Nat.sub (Nat.add (unit r) (Nat.land a (low r))) (Nat.land b (low r))) (low r)
  Nat.sub t (Nat.sub (Nat.add t t) (unit r))

def verifyCost (r d p dp f df : Nat) (t : Lump) : Bool :=
  let v := Nat.shiftLeft t.u (Nat.mul r d)
  let g := last d
  let n := g+1
  let mp := Nat.mul (Nat.sub (betaPack r g) (betaPack r d)) (low r)
  let mf := Nat.sub (unit (Nat.mul r n)) (unit (Nat.mul r (Nat.add d 1)))
  let a := massQ r n mf (round v f)
  let b := massQ r n mp (round v p)
  let x := round (Nat.mul dp t.w) p
  let y := round (Nat.mul df t.w) f
  let z := modgap r (Nat.add (Nat.add x x) t.minus) (Nat.add (Nat.add y y) t.plus)
  Nat.blt (Nat.add t.cost (Nat.mul (Nat.add a b) 2)) z

def mPlan (h : Plan) : Plan :=
  { h with gap := Nat.mul h.r h.m }

def pre (h g : Plan) (a c : Nat) :=
  let r := h.r
  let af := gramPart g a (Nat.mul g.rep (repeat1 g.r g.w))
  let ap := gramPart g c (Nat.mul g.rep (Nat.shiftRight (betaPack g.r g.high) (Nat.mul g.r g.bot)))
  let mat := pickG g r (Nat.add (Nat.add af ap) g.allPad) h.rows
  let y := Nat.mul (repeat1 h.gap h.m) (repeat1 r h.m)
  let z := Nat.sub (shrink g.s h.gap h.m mat) (Nat.shiftLeft y (Nat.sub g.r 1))
  Nat.add z (diag h h.rows)

def pivotStep (h : Plan) (i : Nat) (s : Nat × Nat) :=
  let w := h.gap
  let r := h.r
  let n := Nat.mul w i
  let p := Nat.mul r i
  let t := Nat.add s.1 (pad r (Nat.mul h.m h.m))
  let col := Nat.land (Nat.shiftRight t p) (Nat.mul (repeat1 w h.m) (low r))
  let row := Nat.add (Nat.land (Nat.shiftRight t n) (low w)) (Nat.shiftLeft s.2 p)
  let a := Nat.sub (Nat.land (Nat.shiftRight col n) (low r)) (half r)
  let b := Nat.add (Nat.shiftLeft (repeat1 w h.m) (Nat.sub r 1)) (Nat.shiftLeft s.2 n)
  let z := Nat.mul s.1 a
  let t0 := pad r h.m
  let q := Nat.mul (delta col b) (delta row t0)
  let e := if Nat.ble b col == Nat.ble t0 row then Nat.sub z q else Nat.add z q
  (Nat.div e s.2,a)

def solve (h : Plan) (x : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) (x,1) (pivotStep h) h.m

def inverseM (h g : Plan) (u : Nat) (s : Nat × Nat) :=
  match s with
  | ⟨f,p⟩ => solve h (pre h g (Nat.shiftLeft f u) (Nat.shiftLeft p u))

def back (w : Nat) (xs : List (Nat × Nat)) : Nat × Nat :=
 (Nat.rec (motive := fun _ => List (Nat × Nat)) xs (fun _ l => l.tail) w).headD (1,1)

def timesM (h : Plan) (q : Nat × Nat) (rhs : Nat) :=
  let r := h.r
  let m := Nat.mul r h.m
  let y := Nat.sub (Nat.add rhs (half m)) (pad r h.m)
  let v := delta (Nat.mul q.1 y) (Nat.shiftLeft q.1 (Nat.sub m 1))
  let t := Nat.land (Nat.shiftRight (Nat.add v (pad r (Nat.mul h.m (Nat.add h.m h.m)))) (Nat.sub m r))
    (Nat.mul (repeat1 h.gap h.m) (low r))
  let b := Nat.shiftLeft (repeat1 h.gap h.m) (Nat.sub r 1)
  delta t b

def scaleVector (h : Plan) (b det z : Nat) :=
  let e := Nat.sub b 16
  let m := Nat.add (Nat.mul 2 h.r) 8
  let h0 := Nat.shiftLeft (repeat1 h.gap h.m) (Nat.sub (Nat.add m b) 1)
  let h1 := Nat.shiftLeft (repeat1 h.gap h.m) (Nat.sub m 1)
  Nat.shiftRight (Nat.add (Nat.mul (round (unit (Nat.add e m)) det) z) (Nat.add h0 h1)) m

def gap (r x y : Nat) := modgap r x y

def radius (j : Nat) :=
  Nat.land (Nat.shiftRight 0x17fd020472000000010df000000000826300063c003ffe00009b002489000000000ffe0001ae0008c50000000005000000000002520000800001130000000000d900000000004d00001e00003200000700001d00000500000a000003000002000000000000 (Nat.mul 24 j)) (low 24)
def direct (r d p dp f df : Nat) : Bool :=
  let x := (gap r (round (Nat.shiftLeft df ((Nat.mul r d))) f) (round (Nat.shiftLeft dp ((Nat.mul r d))) p))
  Nat.blt (radius d) x || (Nat.beq d 2 || Nat.beq d 3 || Nat.beq d 5 || Nat.beq d 7) && !(Nat.beq x d)

def cheap (d : Nat) : Bool :=
  (Nat.ble d 27 || Nat.beq d 33 || Nat.beq (Nat.land (Nat.shiftRight 0xa20208828828208a20a08a2802 d) 1) 1)

def cheapTest (r d p dp f df : Nat) : Bool :=
  cheap d && direct r d p dp f df

def accum (f : Nat → Int) (i : Nat) :=
  Nat.rec (motive := fun _ => Int) 0 (fun j z => z + f j) i

def earlyR (n : Nat) (x : Int) (i : Nat) : Int :=
  let z := Nat.rec (motive := fun _ => Int) x (fun _ u => (u+1)/4) (Nat.sub n i)
  (z+1)%4-1

def seqI (a : Nat → Int) : Nat → List Int
  | 0 => [1]
  | k+1 =>
    let l := seqI a k
    let x := - accum (fun j => l[j]?.getD 0 * a (j+1)) (k+1)
    x::l

def sqr (n : Nat) (x : Int) (i : Nat) :=
  let r := seqI (earlyR n x) 9
  accum (fun j => (r[9-j]?.getD 0) * (r[9-(i-j)]?.getD 0)) (Nat.add i 1)

def scores (n x : Nat) : Scores :=
  total (sqr n (prefixP 1 n x).val) (sqr n (prefixF 1 n x).val)

def quick (d : Nat) :=
  Nat.lor (Nat.shiftRight 0x6565656161616161616161595959595959535353534f4f4f4f4f4f4949474747474343434343433d3d3b3b3b3b3b3b3535353535352f2f2f2f2b2b292929292525252525251f1f1d1d1d1d1d1d171717171313111111110d0d0b0b0b0b0b0b0b0b0b0b01 (Nat.mul 8 d)) 0 % 256

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open Finset
noncomputable section

lemma unit_eq (r : ℕ) : unit r = 2^r := by simp [unit, Nat.shiftLeft_eq]
lemma low_eq (r : ℕ) : low r = 2^r - 1 := by rw [low,unit_eq]; rfl
lemma masked (x r : ℕ) : Nat.land x (low r) = x % 2^r := by
  rw [low_eq]
  exact Nat.and_two_pow_sub_one_eq_mod x r

lemma round_eq (x y : ℕ) : round x y = Slim.quot x y := by
  change (x+y/2)/y = (2*x+y)/(2*y)
  rw [←Nat.div_div_eq_div_mul,show (2*x+y)/2=x+y/2 by omega]

lemma modgap_abs (r a b : ℕ) :
    (modgap (r+1) a b:ℤ) = |PF.centered r ((a:ℤ)-b)| := by
  let m := 2^(r+1)
  have hm : 0 < m := by unfold m; positivity
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  let t := (m + a%m - b%m) % m
  have ht : t < m := Nat.mod_lt _ hm
  have hcast : (t:ℤ) = ((a:ℤ)-b) % (m:ℤ) := by
    unfold t
    rw [Int.natCast_mod,Int.natCast_sub (by omega)]
    push_cast
    rw [Int.sub_emod,Int.add_emod]
    simp
  have e : (m:ℤ) = 2^r + 2^r := by simp [m,pow_succ,mul_two]
  have hh : PF.base r = (m:ℤ) := by simp [PF.base,m]
  have hL : ((a:ℤ)-b+2^r) % (m:ℤ) = ((t:ℤ)+2^r) % (m:ℤ) := by
    rw [hcast,Int.emod_add_emod]
  rw [PF.centered,hh,hL]
  unfold modgap
  rw [masked,masked,masked,unit_eq]
  change ((t - (t+t-m):ℕ):ℤ) = |((t:ℤ)+2^r) % (m:ℤ) - 2^r|
  by_cases h : (t:ℤ) < 2^r
  · rw [Int.emod_eq_of_lt (by positivity) (by omega),abs_of_nonneg (by omega)]
    omega
  rw [show (t:ℤ)+2^r = (t-2^r:ℤ)+m by omega, Int.add_emod_right,
    Int.emod_eq_of_lt (by omega) (by omega),abs_of_nonpos (by omega)]
  omega

lemma centered_lt (r : ℕ) (v : ℤ) : |PF.centered r v| ≤ 2^r := by
  have hp : (0:ℤ) < PF.base r := by unfold PF.base; positivity
  have hb : PF.base r = 2^r + 2^r := by rw [PF.base,pow_succ,mul_two]
  have hl := Int.emod_nonneg (v+2^r) hp.ne'
  have hh := Int.emod_lt_of_pos (v+2^r) hp
  rw [PF.centered,abs_le]
  omega

lemma centered_le (r : ℕ) (v : ℤ) : |PF.centered r v| ≤ |v| := by
  by_cases h : |v| < 2^r
  · rw [abs_lt] at h
    have hb : PF.base r = 2^r + 2^r := by rw [PF.base,pow_succ,mul_two]
    rw [PF.centered,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]
  exact (centered_lt _ _).trans (le_of_not_gt h)

lemma modgap_bound (r x y p q : ℕ) :
    (modgap (r+1) (x+x+q) (y+y+p) : ℤ) ≤
      |2 * PF.centered r ((x:ℤ)-y) - ((p:ℤ)-q)| := by
  let m := PF.base r
  let v := ((x:ℤ)-y+2^r) / m
  have hc : PF.centered r ((x:ℤ)-y) = (x:ℤ)-y - v*m := by
    unfold PF.centered v m
    rw [Int.emod_def]
    ring
  have ht : PF.centered r (2 * PF.centered r ((x:ℤ)-y) - ((p:ℤ)-q)) =
      PF.centered r ((↑(x+x+q:ℕ):ℤ)-(↑(y+y+p:ℕ):ℤ)) := by
    rw [hc]
    unfold PF.centered
    push_cast
    rw [show 2 * ((x:ℤ)-y-v*m) - (p-q:ℤ) + 2^r =
      (x+x+q:ℤ)-(y+y+p:ℤ) + 2^r + (-2*v)*PF.base r by unfold m; ring]
    rw [Int.add_mul_emod_self_right]
  rw [modgap_abs,← ht]
  exact centered_le _ _

lemma beta_nat (i : ℕ) (hi : i < 220) : beta i = PF.beta i := by
  have k : (List.range 220).all (fun t => beta t == PF.beta t) = true := by decide +kernel
  exact beq_iff_eq.mp ((List.all_eq_true.mp k) i (List.mem_range.mpr hi))

lemma betaEq (i : ℕ) (hi : i < 220) : (beta i:ℤ) = parityBound i := by
  rw [beta_nat i hi,PF.beta_eq hi]

lemma betaPack_eq (r n : ℕ) (hn : n < 220) :
    betaPack (r+1) n = PF.nword (2^(r+1)) (n+1) PF.beta := by
  induction n with
  | zero => simp [PF.nword,betaPack,PF.beta]
  | succ n ih =>
    have he : betaPack (r+1) (n+1) = betaPack (r+1) n + beta (n+1) <<< ((r+1)*(n+1)) := rfl
    rw [he,ih (by omega),beta_nat _ hn,PF.nword,PF.nword,Nat.shiftLeft_eq,pow_mul]
    rw [sum_range_succ _ (n+1)]

lemma maskP {d h : ℕ} (hd : d ≤ h) (hh : h < 220) (r : ℕ) :
    Nat.mul (Nat.sub (betaPack (r+1) h) (betaPack (r+1) d)) (low (r+1)) =
      PF.selector (2^(r+1)) (h+1) (PF.outBits d) := by
  rw [←PF.mask_product hh,PF.mask_spec,PF.selector,betaPack_eq _ _ hh,betaPack_eq _ _ (by omega),
    ← Slim.bits_after (by omega : d+1 ≤ h+1) PF.beta,low_eq]
  exact congrArg (· * (2^(r+1)-1)) (Nat.add_sub_cancel _ _)

lemma maskF {d h : ℕ} (hd : d ≤ h) (r : ℕ) :
    Nat.sub (unit (Nat.mul (r+1) (h+1))) (unit (Nat.mul (r+1) (d+1))) =
      PF.selector (2^(r+1)) (h+1) (PF.firstBits d) := by
  have h0 : 1 ≤ (2:ℕ)^(r+1) := one_le_pow₀ (by decide)
  have h1 := Slim.geom (2^(r+1)) (d+1) h0
  have h2 := Slim.geom (2^(r+1)) (h+1) h0
  rw [← Slim.bits_after (by omega : d+1 ≤ h+1) (fun _ => 1),add_mul] at h2
  rw [unit_eq,unit_eq,← PF.mask_first,PF.mask_spec,PF.selector]
  change 2^((r+1)*(h+1)) - 2^((r+1)*(d+1)) = _
  rw [pow_mul,pow_mul,← h1,← h2,add_assoc,Nat.add_sub_cancel]

lemma shiftLeft_eq (x y : ℕ) : Nat.shiftLeft x y = x * 2^y := Nat.shiftLeft_eq x y
lemma shiftRight_eq (x y : ℕ) : Nat.shiftRight x y = x / 2^y := Nat.shiftRight_eq_div_pow x y

lemma mass_same (r m mask z : ℕ) :
    massQ (r+1) m mask z = Slim.mass r m mask z := by
  have hh : pad (r+1) m = Replay.heads r m := by
    unfold pad repeat1 Replay.heads
    rw [shiftLeft_eq,low_eq,low_eq]
    rfl
  have mul2 (v : ℕ) : Nat.mul v 2 = 2*v := Nat.mul_comm v 2
  simp only [massQ,Slim.mass,hh,Nat.add_sub_cancel,shiftRight_eq,low_eq,mul2]
  rfl

lemma read_mass (r m d mask a u : ℕ) :
    (massQ (r+1) m mask (round (Nat.shiftLeft u (Nat.mul (r+1) d)) a) : ℤ) =
      PF.readCost r m mask a ((PF.base r)^d * u) := by
  rw [mass_same,round_eq]
  have e := Slim.costMatch r m d mask ⟨a,0⟩ u (by simp [Slim.bounded])
  simp only [Int.toNat_natCast] at e
  rw [←Replay.cost_eq]
  exact e

lemma read_slope (a s w : ℕ) :
    (round (Nat.mul s w) a : ℤ) = PF.readLD a s w := by
  change (round (s*w) a : ℤ) = PF.readLD a s w
  rw [round_eq,Slim.quot_eq,Nat.cast_mul]
  rfl

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries
noncomputable section

def reg (x y : ℕ) : PF.Prefix := ⟨x,y⟩
def quad (u : Lump) : PF.Quad := ⟨u.w,u.u,(u.plus:ℤ)-u.minus,u.cost⟩
def diff (u v : Lump) : PF.Quad :=
  ⟨(u.w:ℤ)-v.w,(u.u:ℤ)-v.u,(u.plus:ℤ)-u.minus-((v.plus:ℤ)-v.minus),u.cost⟩

lemma verify_cost {r d p dp f df : ℕ} {t : Lump} (hd : 11 ≤ d) (hu : d ≤ 99)
    (h : verifyCost (r+1) d p dp f df t = true) :
    PF.qreject r d (last d) (PF.selector (2^(r+1)) (last d + 1) (PF.outBits d))
      (PF.selector (2^(r+1)) (last d+1) (PF.firstBits d)) (reg p dp) (reg f df) (quad t) = true := by
  have hm : d ≤ last d := by unfold last; omega
  have hg : last d < 220 := by unfold last; omega
  let q := fun a => round (Nat.shiftLeft t.u (Nat.mul (r+1) d)) a
  let n := last d+1
  let mf := Nat.sub (unit (Nat.mul (r+1) n)) (unit (Nat.mul (r+1) (d+1)))
  let mp := Nat.mul (Nat.sub (betaPack (r+1) (last d)) (betaPack (r+1) d)) (low (r+1))
  let x := round (Nat.mul dp t.w) p
  let y := round (Nat.mul df t.w) f
  have k : t.cost + (massQ (r+1) n mf (q f) + massQ (r+1) n mp (q p))*2 <
      modgap (r+1) (x+x+t.minus) (y+y+t.plus) := Nat.blt_eq.mp h
  have he := lt_of_lt_of_le (Int.ofNat_lt.mpr k) (modgap_bound r x y t.plus t.minus)
  unfold n mf mp q x y at he
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,read_mass,read_mass,maskP hm hg,
    maskF hm,read_slope,read_slope] at he
  unfold PF.qreject
  apply decide_eq_true
  dsimp only [reg,quad]
  push_cast at he
  rw [mul_comm (2:ℤ),add_comm (PF.readCost _ _ _ _ _)]
  exact he

lemma cheap_guard {d : ℕ} (hd : d ≤ 99) (h : cheap d = true) :
    (radius d:ℤ) = PF.rad d := by
  have table : (List.range 100).all (fun i => decide (cheap i = true → (radius i:ℤ) = PF.rad i)) = true := by
    decide +kernel
  exact (of_decide_eq_true ((List.all_eq_true.mp table) d (List.mem_range.mpr (by omega)))) h

lemma direct_reject {r d p dp f df : ℕ} (hd : 11 ≤ d) (hu : d ≤ 99)
    (h : cheapTest (r+1) d p dp f df = true) :
    PF.direct r d (reg p dp) (reg f df) = true := by
  rw [cheapTest,Bool.and_eq_true] at h
  have e := cheap_guard hu h.1
  have off : (Nat.beq d 2 || Nat.beq d 3 || Nat.beq d 5 || Nat.beq d 7) = false := by
    have h0 (j : ℕ) (hj : j < 11) : Nat.beq d j = false := by
      apply Bool.eq_false_iff.mpr
      intro he; have := Nat.beq_eq.mp he; omega
    rw [h0 2 (by decide),h0 3 (by decide),h0 5 (by decide),h0 7 (by decide)]
    rfl
  have b := h.2
  simp only [direct,off,Bool.false_and,Bool.or_false,Nat.blt_eq,gap] at b
  have slope (x y : ℕ) : (round (Nat.shiftLeft y (Nat.mul (r+1) d)) x:ℤ) =
      PF.readLD x y (PF.base r ^ d) := by
    have hz : (Nat.shiftLeft y (Nat.mul (r+1) d) : ℤ) = y * (PF.base r)^d := Slim.shift_cast r d y
    rw [round_eq,Slim.quot_eq,hz]
    rfl
  have k := Int.ofNat_lt.mpr b
  rw [e,modgap_abs,slope,slope] at k
  unfold PF.direct
  apply decide_eq_true
  dsimp only [reg]
  left
  apply lt_of_lt_of_le k
  let a := PF.readLD p dp (PF.base r ^ d) - PF.readLD f df (PF.base r ^ d)
  have hh : PF.centered r (PF.readLD f df (PF.base r ^ d)-PF.readLD p dp (PF.base r ^ d)) =
      PF.centered r (-PF.centered r a) := by
    let z := (a+2^r) / PF.base r
    have eq : PF.centered r a = a - z * PF.base r := by
      unfold PF.centered z
      rw [Int.emod_def]
      ring
    rw [eq,PF.centered,PF.centered]
    rw [show -(a-z*PF.base r)+2^r = (PF.readLD f df (PF.base r ^ d) -
      PF.readLD p dp (PF.base r ^ d))+2^r+z*PF.base r by unfold a; ring,Int.add_mul_emod_self_right]
  rw [hh]
  exact (centered_le r _).trans (le_of_eq (abs_neg _))

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset
noncomputable section

lemma sequence_sum (f : ℕ → ℤ) (n : ℕ) :
    accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    change accum f n + f n = _
    rw [ih,sum_range_succ]

lemma early_eq (n : ℕ) (x : ℤ) (i : ℕ) : earlyR n x i = PF.early n x i := by
  have e (k : ℕ) : Nat.rec (motive := fun _ => ℤ) x (fun _ u => (u+1)/4) k = PF.shorten k x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have g (y : ℤ) : PF.shorten (k+1) y = (PF.shorten k y + 1) / 4 := by
        clear ih
        induction k generalizing y with
        | zero => rfl
        | succ k ih =>
          conv_lhs => rw [PF.shorten,ih]
          conv_rhs => rw [PF.shorten]
      rw [g]
      simp only [ih]
  simp only [earlyR,PF.early,e]
  rfl

lemma seqI_eq {a : Series} (ha : constantCoeff a = 1)
    {v : ℕ → ℤ} {n : ℕ} (hv : ∀ i ≤ n, v i = coeff i a)
    (i : ℕ) (hi : i ≤ n) :
    ((seqI v n)[n-i]?).getD 0 = coeff i (PF.recip a) := by
  induction n generalizing i with
  | zero =>
    have he := congrArg (coeff 0) (PF.mul_recip ha)
    simp only [coeff_zero_eq_constantCoeff,map_mul,ha,one_mul,map_one] at he
    have : i = 0 := by omega
    subst i
    simpa [seqI,coeff_zero_eq_constantCoeff] using he.symm
  | succ n ih =>
    have ih' := ih (fun j hj => hv j (by omega))
    rcases eq_or_lt_of_le hi with rfl|h
    · rw [Nat.sub_self,seqI,List.getElem?_cons_zero,Option.getD_some,sequence_sum]
      have he := congrArg (coeff (n+1)) (PF.mul_recip ha)
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
        Nat.sub_zero,coeff_zero_eq_constantCoeff,ha,one_mul,coeff_one,if_neg (by omega)] at he
      have ef : (∑ j ∈ range (n+1), ((seqI v n)[j]?).getD 0 * v (j+1)) =
          ∑ j ∈ range (n+1), coeff (j+1) a * coeff (n+1-(j+1)) (PF.recip a) := by
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        have g := ih' (n-j) (by omega)
        rw [show n-(n-j)=j by omega] at g
        rw [g,hv _ (by omega),show n+1-(j+1)=n-j by omega,mul_comm]
      rw [ef]
      linarith
    rw [show n+1-i = (n-i)+1 by omega,seqI,List.getElem?_cons_succ]
    exact ih' _ (by omega)

lemma sqr_ok {a : Series} (ha : constantCoeff a = 1) (hb : ∀ i, |coeff i a| ≤ 1)
    {n d i : ℕ} (hn : 9 ≤ n) (hd : 9 ≤ d) (hi : i ≤ 9) :
    sqr n (PF.encode 1 n a).val i = PF.invSquare a d i := by
  have h (j : ℕ) (hj : j ≤ 9) :
      ((seqI (earlyR n (PF.encode 1 n a).val) 9)[9-j]?).getD 0 =
        coeff j (PF.recip (PF.keep d a)) := by
    apply seqI_eq (PF.keep_const d ha) _ j hj
    intro k hk
    rw [early_eq,PF.read_early hb (by omega),PF.keep_coeff,if_pos (by omega)]
  unfold sqr
  rw [sequence_sum,PF.invSquare,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  change j < i+1 at hj
  rw [h j (by omega),h (i-j) (by omega)]

lemma accum_eq (f : ℕ → ℤ) (n : ℕ) :
    accumulate f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate,ih,sum_range_succ]

lemma bias_eq {p g b a : ℕ → ℤ} {d t : ℕ}
    (hg : ∀ i ≤ t, g i = p i) (ha : ∀ i ≤ t, a (d+1+i) = b (d+1+i)) :
    bias g a d t = PF.bias p b d t := by
  rw [bias,accum_eq,PF.bias]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [hg _ (by omega),ctr,PF.ctr,ha _ (by omega)]

lemma span_eq {p g b a : ℕ → ℤ} {d t : ℕ}
    (hg : ∀ i ≤ t, g i = p i) (ha : ∀ i ≤ t, a (d+1+i) = b (d+1+i)) :
    spanErr g a d t = PF.spanErr p b d t := by
  rw [spanErr,accum_eq,PF.spanErr]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [hg _ (by omega),Int.natCast_natAbs]
  congr 1
  rw [off,accum_eq,PF.off]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [ha i (by omega),ha (j-i) (by omega)]

def Accurate (d : ℕ) (P F : Series) (k : ℕ → ℤ × ℤ) :=
  ∀ i ≤ last d, k i = (PF.amend d (PF.invSquare P d) (PF.invSquare F d) i,
    PF.allowance d (PF.invSquare P d) (PF.invSquare F d) i)

lemma scores_ok {F P : Series} {n x d : ℕ} (s : PF.Feasible F P) (h : PF.Matches F P n x)
    (hn : 9 ≤ n) (hd : 9 ≤ d) (hh : d ≤ 99) : Accurate d P F (scores n x d) := by
  have ep := (h 1).1
  have ef := (h 1).2
  rw [Replay.preP] at ep
  rw [Replay.preF] at ef
  have hp : (Replay.prefixP 1 n x).val = (PF.encode 1 n P).val := congrArg PF.Prefix.val ep.symm
  have hf : (Replay.prefixF 1 n x).val = (PF.encode 1 n F).val := congrArg PF.Prefix.val ef.symm
  intro i hi
  unfold last at hi
  simp only [scores,total,PF.amend,PF.allowance,PF.correction,PF.uncertainty,hp,hf]
  by_cases heu : 2*(d+1) ≤ i
  · simp only [if_pos heu]
    let t := i-2*(d+1)
    have bound (j : ℕ) : |coeff j P| ≤ 1 := (s.bp j).trans (by unfold parityBound; split <;> simp)
    have e1 (j : ℕ) (hj : j ≤ t) := sqr_ok s.p0 bound hn hd (show j ≤ 9 by unfold t at hj; omega)
    have e2 (j : ℕ) (hj : j ≤ t) := sqr_ok s.f0 s.bf hn hd (show j ≤ 9 by unfold t at hj; omega)
    have e3 : ∀ j ≤ t, (fun i => (Replay.beta i:ℤ)) (d+1+j) = parityBound (d+1+j) := by
      intro j hj
      unfold t at hj
      exact PF.beta_eq (by omega)
    have e4 : ∀ j ≤ t, (fun _ : ℕ => (1:ℤ)) (d+1+j) = (fun _ : ℕ => (1:ℤ)) (d+1+j) := by simp
    rw [bias_eq e1 e3,bias_eq (a := fun _ => 1) (b := fun _ => 1) e2 e4,span_eq e1 e3,span_eq (a := fun _ => 1) (b := fun _ => 1) e2 e4]
  simp [heu]

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries
noncomputable section

lemma aN (a b : ℕ) : Nat.add a b = a+b := rfl
lemma mN (a b : ℕ) : Nat.mul a b = a*b := rfl
lemma lN (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

lemma deq (t a : ℕ) : (delta t a:ℤ) = |(t:ℤ)-a| := by
  change ((t-a+(a-t):ℕ):ℤ) = _
  rw [abs_eq_max_neg]
  omega

lemma dgrow (k : ℕ → ℤ × ℤ) (r j t a : ℕ) (x y : Lump) (hc : 0 ≤ (k j).2) :
    diff (grown (fromUnit k (r+1) j) t a x) (grown (fromUnit k (r+1) j) a a y) =
      PF.qadd (PF.qitem r j ((t:ℤ)-a) (k j).1 (k j).2) (diff x y) := by
  have e : (k j).1 = (↑(k j).1.toNat:ℤ) - ↑(-(k j).1).toNat := by omega
  simp only [grown,fromUnit,unit,diff,PF.qadd,PF.qitem,aN,mN,lN,Nat.cast_add,Nat.cast_mul,
    Slim.shift_cast,deq,Int.toNat_of_nonneg hc,Nat.cast_one]
  congr 1
  all_goals try ring1
  conv => rhs; rw [e]
  ring

lemma single (k : ℕ → ℤ × ℤ) (r j : ℕ) (hc : 0 ≤ (k j).2) :
    quad (fromUnit k (r+1) j) = PF.qitem r j 1 (k j).1 (k j).2 := by
  have e := dgrow k r j 1 0 lump0 lump0 hc
  simpa [diff,grown,lump0,PF.qadd,delta,aN,mN,quad,fromUnit,PF.qitem] using e

def good (d j : ℕ) := decide (1 ≤ j ∧ j ≤ last d) && Slim.isPrim j

lemma indices {d : ℕ} (hd : 11 ≤ d) (hh : d ≤ 99) :
    (which d).length ≤ 32 ∧ (∀ j ∈ which d, good d j = true) ∧ good d (quick d) = true := by
  have tab : (List.range 100).all (fun i => decide (i < 11) ||
      (decide ((which i).length ≤ 32) && (which i).all (good i) && good i (quick i))) = true := by
    decide +kernel
  have := List.all_eq_true.mp tab d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at this
  exact ⟨(this.resolve_left (by omega)).1.1,(this.resolve_left (by omega)).1.2,
    (this.resolve_left (by omega)).2⟩

lemma row_ok {d j : ℕ} {k : ℕ → ℤ × ℤ} {P F : Series} (hk : Accurate d P F k)
    (hj : good d j = true) (r : ℕ) (z : ℤ) :
    1 ≤ j ∧ 0 ≤ (k j).2 ∧ PF.isQuad r d (last d) P F |z| (PF.qitem r j z (k j).1 (k j).2) := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hj
  rw [hk j hj.1.2]
  refine ⟨hj.1.1,PF.allowance_pos ..,PF.qitem_ok hj.1.2 ?_ rfl rfl _ _⟩
  rw [←PF.rad_ok,Slim.radius_zero hj.2]

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open Replay
noncomputable section

def safe (c : Format) : Bool :=
  decide (c.top ≤ 99 ∧ 1 ≤ c.maxBits) && (List.range (c.top+1)).all (fun i =>
    fitsB c.r i i 1 && fitsB c.r i (last i) c.limit)

lemma guard_ok {c : Format} (hc : safe c = true) {d : ℕ} (hd : d ≤ c.top) :
    c.top ≤ 99 ∧ 1 ≤ c.maxBits ∧ PF.Fits c.r d d 1 ∧ PF.Fits c.r d (last d) c.limit := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hc
  have h := hc.2 d (by omega)
  exact ⟨hc.1.1,hc.1.2,PF.fits_of_true h.1,PF.fits_of_true h.2⟩

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries
noncomputable section

lemma reg_ok {r d : ℕ} {A : Series} (h0 : constantCoeff A = 1) (ha : ∀ i, |coeff i A| ≤ 1)
    (hb : (d:ℤ)+2 ≤ PF.base r) :
    1 ≤ (PF.encode r d A).val ∧ 1 ≤ (PF.encode r d A).slope := by
  induction d with
  | zero => rw [PF.encode_zero h0]; exact ⟨le_rfl,le_rfl⟩
  | succ d ih =>
    have hi := ih (by omega)
    have hv := one_mul (PF.base r) ▸ mul_le_mul_of_nonneg_right hi.1 (by omega : 0 ≤ PF.base r)
    have hs := one_mul (PF.base r) ▸ mul_le_mul_of_nonneg_right hi.2 (by omega : 0 ≤ PF.base r)
    have hv' := (abs_le.mp (ha (d+1))).1
    have hs' := mul_le_mul_of_nonneg_left hv' (by positivity : (0:ℤ) ≤ (↑(d+1:ℕ):ℤ)+1)
    rw [mul_neg_one] at hs'
    rw [PF.encode_step]
    dsimp only [PF.push]
    omega

lemma reg_zero {r d p dp : ℕ} {A : Series} (hp : reg p dp = PF.encode r d A)
    (e : coeff (d+1) A = 0) :
    reg (Nat.shiftLeft p (r+1)) (Nat.shiftLeft dp (r+1)) = PF.encode r (d+1) A := by
  rw [PF.encode_step,←hp,e]
  rw [shiftLeft_eq,shiftLeft_eq]
  simp [PF.push,reg,PF.base]

lemma reg_plus {r d p dp : ℕ} {A : Series} (hp : reg p dp = PF.encode r d A)
    (e : coeff (d+1) A = 1) :
    reg (Nat.add (Nat.shiftLeft p (r+1)) 1) (Nat.add (Nat.shiftLeft dp (r+1)) (d+1+1)) =
      PF.encode r (d+1) A := by
  rw [PF.encode_step,←hp,e]
  rw [shiftLeft_eq,shiftLeft_eq]
  simp [PF.push,reg,PF.base]

lemma reg_minus {r d p dp : ℕ} {A : Series} (hp : reg p dp = PF.encode r d A)
    (h0 : constantCoeff A = 1) (ha : ∀ i, |coeff i A| ≤ 1) (hb : (d:ℤ)+2 ≤ PF.base r)
    (e : coeff (d+1) A = -1) :
    reg (Nat.sub (Nat.shiftLeft p (r+1)) 1) (Nat.sub (Nat.shiftLeft dp (r+1)) (d+1+1)) =
      PF.encode r (d+1) A := by
  have hi := reg_ok h0 ha hb
  rw [←hp] at hi
  have hv : 1 ≤ p * 2^(r+1) := by
    exact Nat.mul_pos (by exact_mod_cast (show 1 ≤ (p:ℤ) from hi.1)) (by positivity)
  have hs : d+1+1 ≤ dp * 2^(r+1) := by
    have h : 1 ≤ dp := by exact_mod_cast (show 1 ≤ (dp:ℤ) from hi.2)
    have h' : d+2 ≤ (2:ℕ)^(r+1) := by unfold PF.base at hb; exact_mod_cast hb
    exact h'.trans (Nat.le_mul_of_pos_left _ h)
  rw [PF.encode_step,←hp,e]
  change reg (Nat.shiftLeft p (r+1) - 1) (Nat.shiftLeft dp (r+1) - (d+1+1)) = _
  rw [shiftLeft_eq,shiftLeft_eq]
  simp only [PF.push,reg,PF.base,Int.natCast_sub hv,Int.natCast_sub hs]
  push_cast
  congr 1
  ring

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Replay
noncomputable section

lemma begin_ok {r d : ℕ} {A : Series} {a : Prefix}
    (h0 : constantCoeff A = 1) (ha : ∀ i, |coeff i A| ≤ 1)
    (hb : (d:ℤ)+2 ≤ PF.base r) (hp : PF.encode r d A = a.gt) :
    reg a.val.toNat a.slope.toNat = PF.encode r d A := by
  have h := reg_ok h0 ha hb
  rw [hp] at h ⊢
  dsimp only [Prefix.gt] at h
  simp only [reg,Prefix.gt,Int.toNat_of_nonneg (show 0 ≤ a.val by omega),
    Int.toNat_of_nonneg (show 0 ≤ a.slope by omega)]

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open Replay
noncomputable section

def joinP (x y : ℕ → ℕ) (v : ℕ) :=
  let z := x v
  if z = 0 then 0 else y z

lemma joinP_ok {x y : ℕ → ℕ} {v : ℕ} (h : joinP x y v ≠ 0) : x v ≠ 0 ∧ y (x v) ≠ 0 := by
  by_cases he : x v = 0
  · simp [joinP,he] at h
  exact ⟨he,by simpa [joinP,he] using h⟩

lemma calc_ok {n : ℕ} {y : ℕ → ℕ → ℕ} {x v : ℕ} (hn : n < 220)
    (h : (if beta n = 1 then joinP (y x) (y (x+1)) else y x) v ≠ 0) :
    y x v ≠ 0 ∧ (PF.beta n = 1 → y (x+1) (y x v) ≠ 0) := by
  rw [beta_nat n hn] at h
  split at h
  · exact ⟨(joinP_ok h).1,fun _ => (joinP_ok h).2⟩
  exact ⟨h,fun he => by contradiction⟩

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.PF.Extra
open Jet.Harbor PowerSeries
noncomputable section

def modulus : ℤ := 309485009821345068724781056

lemma lane24 (x : ℕ) :
    ((Nat.land x 309485009821345068724781055 : ℕ) : ℤ) = (x:ℤ) % modulus := by
  have e : Nat.land x 309485009821345068724781055 = x % 2^88 :=
    Nat.and_two_pow_sub_one_eq_mod x 88
  rw [e,Int.natCast_mod]
  rfl

lemma mag_lt (i x y : ℕ) : (mag i x y:ℤ) < modulus := by
  rw [mag,lane24]
  exact Int.emod_lt_of_pos _ (by decide)

lemma mag_read (i x y : ℕ) :
    (mag i x y:ℤ) ≡ readLD x y (base bits24^i) [ZMOD modulus] := by
  rw [mag,lane24]
  change (round (y <<< ((bits24+1)*i)) x:ℤ) % modulus ≡ _ [ZMOD _]
  rw [round_eq,Slim.quot_eq,Slim.shift_cast]
  exact Int.emod_emod ..

lemma cent (x : ℤ) : x ≡ centered bits24 x [ZMOD modulus] := by
  have h : base bits24 = modulus := by decide
  rw [centered,h]
  have ht : x+2^bits24 ≡ (x+2^bits24) % modulus [ZMOD modulus] :=
    (Int.emod_emod ..).symm
  have hq := ht.sub_right (2^bits24)
  rwa [add_sub_cancel_right] at hq

lemma mag_diff {p dp f df : ℕ} (i : ℕ) :
    (↑(Nat.sub (Nat.add 309485009821345068724781056 (mag i p dp)) (mag i f df)):ℤ) ≡
      cdiff (reg p dp) (reg f df) i [ZMOD modulus] := by
  have e := (mag_read i p dp).sub (mag_read i f df)
  have h := e.trans (cent _)
  have lb := mag_lt i f df
  unfold modulus at lb
  change (((309485009821345068724781056+mag i p dp-mag i f df:ℕ):ℤ)) ≡ _ [ZMOD modulus]
  rw [Int.natCast_sub (by omega),Nat.cast_add,Nat.cast_ofNat]
  rw [add_sub_assoc]
  have k : (309485009821345068724781056:ℤ) ≡ 0 [ZMOD modulus] := by decide
  simpa only [zero_add,cdiff,reg] using k.add h

lemma mag_alone {i p dp : ℕ} (hi : 0 < i) :
    (mag i p dp:ℤ) ≡ alone i (reg p dp) [ZMOD modulus] := by
  let v := base bits24^i
  have hv : 0 < v := by unfold v base; positivity
  have eq : readLD v v v = v := by
    unfold readLD nearest
    rw [show 2*(v*v)+v = v + v*(2*v) by ring, Int.add_mul_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
  have he : modulus = base bits24 := by decide
  have h0 : (0:ℤ) ≡ readLD v v v [ZMOD modulus] := by
    rw [eq,Int.modEq_iff_dvd,sub_zero,he]
    exact dvd_pow_self _ hi.ne'
  have q := (mag_read i p dp).sub h0
  rw [sub_zero] at q
  exact q.trans (cent _)

lemma constants {i : ℕ} (hi : i ≤ 19) :
    (bot i:ℤ) = bottom24 i ∧ (totalR i:ℤ) = bottom24 i + top24 i ∧ (totalR i:ℤ) < modulus := by
  have h : (List.range 20).all (fun j => decide ((bot j:ℤ) = bottom24 j ∧
      (totalR j:ℤ) = bottom24 j + top24 j ∧ (totalR j:ℤ) < modulus)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

lemma live_ok {i x y z : ℕ} {a b c : ℤ} (hi : i ≤ 19)
    (hx : (x:ℤ) ≡ a [ZMOD modulus]) (hy : (y:ℤ) ≡ b [ZMOD modulus])
    (hz : (z:ℤ) ≡ c [ZMOD modulus]) (hby : (y:ℤ) < modulus) (hbz : (z:ℤ) < modulus)
    (h : between24 i (a-2*b-4*c) = true) : live i x y z = true := by
  obtain ⟨eb,et,ht⟩ := constants hi
  have hp : (2475880078570760549798248448:ℤ) ≡ 0 [ZMOD modulus] := by decide
  have e := ((hp.add hx).add_right (bot i)).sub ((hy.mul_left 2).add (hz.mul_left 4))
  rw [zero_add] at e
  rw [between24,decide_eq_true_eq] at h
  rw [live,Nat.ble_eq,←Int.ofNat_le,lane24]
  have hh : 2*y+4*z ≤ 2475880078570760549798248448 + x + bot i := by
    unfold modulus at hby hbz
    omega
  change ((↑(2475880078570760549798248448+x+bot i-(2*y+4*z):ℕ):ℤ) % modulus) ≤ _
  rw [Int.natCast_sub hh]
  push_cast
  rw [show _ = _ from (e : (_:ℤ) % modulus = _), Int.emod_eq_of_lt (by omega) (by omega)]
  omega

end
end PartitionNine.PF.Extra

namespace PartitionNine.PF.Extra
open Jet.Harbor PowerSeries
noncomputable section

lemma ae {e : ℕ → ℤ} (he : ∀ i, e i = 1 ∨ e i = -1) (i : ℕ) : |coeff i (mk e)| ≤ 1 := by
  rw [coeff_mk]
  rcases he i with h|h <;> simp [h]

lemma oknext {a b n : ℕ} {e : ℕ → ℤ} (he : ∀ j, e j = 1 ∨ e j = -1) (h0 : e 0 = 1)
    (hn : n ≤ 19) (ha : reg a b = encode bits24 n (mk e)) (g : ℕ → ℕ → Bool)
    (step : ∀ x y, reg x y = encode bits24 (n+1) (mk e) → g x y = true) :
    next24 g (n+1) a b = true := by
  rw [next24,Bool.or_eq_true]
  have hr : coeff (n+1) (mk e) = 1 ∨ coeff (n+1) (mk e) = -1 := by rw [coeff_mk]; apply he
  rcases hr with hr|hr
  · exact Or.inl (step _ _ (reg_plus ha hr))
  have hf : constantCoeff (mk e) = 1 := by simpa [←coeff_zero_eq_constantCoeff] using h0
  have hb : (n:ℤ)+2 ≤ base bits24 := by rw [show base bits24 = modulus by decide]; unfold modulus; omega
  exact Or.inr (step _ _ (reg_minus ha hf (ae he) hb hr))

lemma m_ok {n a b : ℕ} {e : ℕ → ℤ} (he : ∀ i, e i = 1 ∨ e i = -1) (h0 : e 0 = 1)
    (hn : n ≤ 19) (hp : 0 < n) (hr : reg a b = encode bits24 n (mk e)) :
    (mag n a b:ℤ) ≡ coeff n (ld (mk e)) [ZMOD modulus] := by
  have h := mag_alone (p := a) (dp := b) hp
  rwa [hr,alone_e he h0 (by omega : n ≤ 38)] at h

theorem walk24 {c : ℕ → ℕ → ℤ} {w : ℕ → ℕ} (he : ∀ k i, c k i = 1 ∨ c k i = -1)
    (h0 : ∀ k, c k 0 = 1) (t m a b u v : ℕ)
    (ht : t+m ≤ 19) (hw : ∀ i ≤ t+m, (w i:ℤ) ≡ coeff (2*i) (ld (product c) - ld (mk (c 1))) [ZMOD modulus])
    (ha : reg a b = encode bits24 m (mk (c 2))) (hu : reg u v = encode bits24 (m/2) (mk (c 4))) :
    route w t m a b u v = true := by
  induction t generalizing m a b u v with
  | zero => rfl
  | succ t ih =>
    rw [route]
    apply oknext (he 2) (h0 2) (by omega) ha
    intro g h hg
    have hh := projected24 he h0 (m+1)
    have hx := hw (m+1) (by omega)
    have hy := m_ok (he 2) (h0 2) (by omega) (by omega) hg
    have rest := ih (m+1) g h
    change (if Nat.beq (Nat.mod (m+1) 2) 0 then _ else _) = _
    split
    · rename_i e
      have ee : (m+1)%2 = 0 := Nat.beq_eq.mp e
      have ej : (m+1)/2 = m/2+1 := by omega
      rw [if_pos ee,ej] at hh
      change next24 _ ((m+1)/2) u v = true
      simp only [show Nat.div (m+1) 2 = m/2+1 from ej,ej]
      apply oknext (he 4) (h0 4) (by omega) hu
      intro p q hp
      rw [Bool.and_eq_true]
      refine ⟨live_ok (i := m+1) (by omega) hx hy (m_ok (he 4) (h0 4) (by omega) (by omega) hp)
        (mag_lt ..) (mag_lt ..) hh, ?_⟩
      apply rest p q (by omega) (fun i hi => hw i (by omega)) hg
      rwa [ej]
    rename_i e
    have ee : (m+1)%2 ≠ 0 := fun k => e (Nat.beq_eq.mpr k)
    rw [if_neg ee] at hh
    rw [Bool.and_eq_true]
    refine ⟨live_ok (i := m+1) (by omega) hx hy (by decide : ((0:ℕ):ℤ) ≡ 0 [ZMOD modulus])
      (mag_lt ..) (by decide) hh, ?_⟩
    apply rest u v (by omega) (fun i hi => hw i (by omega)) hg
    rwa [show (m+1)/2 = m/2 by omega]

theorem screen_ok {F P : Series} {d p dp f df : ℕ} (s : Feasible F P)
    (hd : d ≤ 38) (hp : reg p dp = encode bits24 d P) (hf : reg f df = encode bits24 d F) :
    screen d p dp f df = true := by
  have bp (j : ℕ) := (s.bp j).trans (show parityBound j ≤ 1 by unfold parityBound; split <;> simp)
  obtain ⟨c,he,h0,g,h⟩ := s.src
  have one (k : ℕ) : constantCoeff (mk (c k)) = 1 := by simpa [←coeff_zero_eq_constantCoeff] using h0 k
  unfold screen
  apply walk24 he h0 _ _ _ _ _ _ (by change d/2+0 ≤ 19; omega)
  · intro i hi
    have h1 : i ≤ d/2+0 := hi
    have q := mag_diff (p := p) (dp := dp) (f := f) (df := df) (2*i)
    rw [hp,hf,cdiff_ok hd (by omega) s.p0 s.f0 bp s.bf,h,g] at q
    exact q
  · rw [encode_zero (one 2)]; rfl
  · rw [show 0/2 = (0:ℕ) by rfl,encode_zero (one 4)]; rfl

end
end PartitionNine.PF.Extra

namespace PartitionNine.PF
open Finset PowerSeries
noncomputable section
theorem dual_bound {m d : ℕ} (hm : m ≤ 2*d+2) (w : ℕ → ℤ)
    {a b : Series} (ha : constantCoeff a = 1) (hb : constantCoeff b = 1)
    {A B T : ℕ → ℤ} (hA : ∀ i, |coeff i a| ≤ A i) (hB : ∀ i, |coeff i b| ≤ B i)
    (hT : ∀ i, |coeff i (ld a - ld b)| ≤ T i) :
    |pairing m w (ld (keep d a) - ld (keep d b))| ≤
      (∑ i ∈ range m, |w i| * T i) + tailCost m d A w (keep d a) +
        tailCost m d B w (keep d b) := by
  have e : pairing m w (ld (keep d a) - ld (keep d b)) =
      pairing m w (ld a - ld b) -
      pairing m (fun i => w i*i) ((a-keep d a)*recip (keep d a)) +
      pairing m (fun i => w i*i) ((b-keep d b)*recip (keep d b)) := by
    rw [pairing_sub,pairing_sub,weighted_ld hm ha,weighted_ld hm hb]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (pairing_le (fun i _ => hT i)) (keep_le hA w)))
    (keep_le hB w))

lemma trim_eq {n d : ℕ} {a : Series} (h : n ≤ d) (h0 : constantCoeff a = 1)
    {i : ℕ} (hi : i ≤ n) :
    coeff i (recip (keep n a)) = coeff i (recip (keep d a)) := by
  have h1 : X^(n+1) ∣ keep d a - keep n a := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [map_sub,keep_coeff,keep_coeff,if_pos (by omega),if_pos (by omega),sub_self]
  have e : recip (keep n a) - recip (keep d a) =
      (keep d a - keep n a) * recip (keep d a) * recip (keep n a) := by
    rw [sub_mul, mul_recip (keep_const d h0),sub_mul,one_mul,
      mul_right_comm (keep n a),mul_recip (keep_const n h0),one_mul]
  have h2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 (recip (keep d a))) (recip (keep n a))
  rw [←e] at h2
  have h3 := X_pow_dvd_iff.mp h2 i (by omega)
  rwa [map_sub,sub_eq_zero] at h3

lemma narrow_sub {n d : ℕ} (h : n ≤ d) (a : Series) : narrow d (keep n a) :=
  fun i hi => narrow_keep n a i (h.trans_lt hi)

lemma rev_move {n d : ℕ} (h : n ≤ d) (B : ℤ) (a : Series) :
    rev B d (keep n a) = rev B n (keep n a) * B^(d-n) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  induction l with
  | zero => simp
  | succ l ih =>
    rw [←Nat.add_assoc,rev_step,ih (by omega),narrow_keep n a _ (by omega),add_zero,Nat.add_sub_cancel_left,
      show n+l+1-n=l+1 by omega,pow_succ,mul_assoc]

lemma tail_short {n d j : ℕ} (h : n ≤ d) (hj : j ≤ d+n+1)
    (a : Series) (h0 : constantCoeff a = 1) (q : ℕ → ℤ) :
    tailCost (j+1) d q (unitRow j) (keep n a) =
      tailCost (j+1) d q (unitRow j) (keep d a) := by
  apply sum_congr rfl
  intro i hi
  by_cases g : i ≤ d
  · simp [g]
  congr 2
  apply sum_congr rfl
  intro l hl
  have := mem_range.mp hl
  rw [trim_eq h h0 (show l-i ≤ n by omega)]

lemma read_short {r n d j : ℕ} {b : ℕ → ℤ} {q : ℕ → ℕ} {A : Series}
    (fit : Fits r d j 1) (h : n ≤ d) (hj : j ≤ d+n+1)
    (h0 : constantCoeff A = 1) (ha : ∀ i, |coeff i A| ≤ 1)
    (hq : ∀ i, q i = 0 ∨ q i = 1) (hb : ∀ i, (q i:ℤ) = if i ≤ d then 0 else b i) :
    readCost r (j+1) (selector (2^(r+1)) (j+1) q)
      (rev (base r) n (keep n A) * (base r)^(d-n)) ((base r)^d * (j*(base r)^j)) =
      tailCost (j+1) d b (unitRow j) (keep d A) := by
  have hw (i : ℕ) (_ : i ≤ j) : |unitRow j i| ≤ 1 := by rw [unitRow]; split <;> simp
  have hm := read_cost fit hw (narrow_sub h A) (keep_const n h0) (small_keep ha n)
    (q := q) (fun i _ => hq i)
  have e : word (base r) (j+1) (fun i => unitRow j i * i) = j*(base r)^j := by
    simp [word,unitRow,ite_mul]
  rw [rev_move h,e] at hm
  simp_rw [hb] at hm
  rw [←tail_short h hj A h0 b]
  exact hm

end
end PartitionNine.PF

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset
noncomputable section
def lowCost (r d j x y : Nat) :=
  let v := Nat.shiftLeft j (Nat.mul r (Nat.add j d))
  let n := Nat.add j 1
  let mp := Nat.mul (Nat.sub (betaPack r j) (betaPack r d)) (low r)
  let mf := Nat.sub (unit (Nat.mul r n)) (unit (Nat.mul r (Nat.add d 1)))
  Nat.add (massQ r n mf (round v x)) (massQ r n mp (round v y))

def q2 (d : Nat) := Nat.land (Nat.shiftRight 0x6767676565656565656565616161616161595959595353535353534f4f4949494947474747474743433d3d3d3d3d3d3b3b3b3b3b3b353535352f2f2b2b2b2b29292929292925251f1f1f1f1f1f1d1d1d1d17171313131311110d0d0d0d0d0d0d0d0d0d0b (Nat.mul 8 d)) 255

def lower (r n x y d j : Nat) :=
  let i := Nat.mul r (Nat.sub d n)
  lowCost r d j (Nat.shiftLeft x i) (Nat.shiftLeft y i)

def singleCheck (lowB : Nat → Nat → Nat) (r d p dp f df j : Nat) :=
  let v := Nat.mul r j
  let x := round (Nat.shiftLeft dp v) p
  let y := round (Nat.shiftLeft df v) f
  Nat.blt (lowB d j) (modgap r x y)

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset
noncomputable section

lemma scaledJ (r d j : ℕ) :
    Nat.shiftLeft j (Nat.mul (r+1) (Nat.add j d)) =
      Nat.shiftLeft (Nat.shiftLeft j (Nat.mul (r+1) j)) (Nat.mul (r+1) d) := by
  simp only [shiftLeft_eq]
  change j * 2^((r+1)*(j+d)) = j * 2^((r+1)*j) * 2^((r+1)*d)
  rw [mul_add,pow_add,mul_assoc]

lemma slopeJ (r j a b : ℕ) :
    (round (Nat.shiftLeft b (Nat.mul (r+1) j)) a : ℤ) = PF.readLD a b (PF.base r^j) := by
  have h := Slim.shift_cast r j b
  rw [round_eq,Slim.quot_eq]
  unfold PF.readLD
  rw [←h]
  rfl

lemma lower_ok {F P : Series} {r n d j x y : ℕ} (s : PF.Feasible F P)
    (fit : PF.Fits r d j 1) (hd : n ≤ d) (hg : d ≤ j) (hj : j ≤ d+n+1) (hu : j < 220)
    (hx : (x:ℤ) = (PF.encode r n F).val) (hy : (y:ℤ) = (PF.encode r n P).val) :
    (lower (r+1) n x y d j:ℤ) =
      PF.tailCost (j+1) d parityBound (PF.unitRow j) (PF.keep d P) +
      PF.tailCost (j+1) d (fun _ => 1) (PF.unitRow j) (PF.keep d F) := by
  have hp (i : ℕ) := (s.bp i).trans (show parityBound i ≤ 1 by unfold parityBound; split <;> simp)
  have op (i : ℕ) : (PF.outBits d i:ℤ) = if i ≤ d then 0 else parityBound i := by
    simp only [PF.outBits,parityBound]
    split_ifs <;> simp
  have ofi (i : ℕ) : (PF.firstBits d i:ℤ) = if i ≤ d then 0 else 1 := by
    simp [PF.firstBits,apply_ite]
  have he (u k : ℕ) : ((Nat.shiftLeft u (Nat.mul (r+1) k):ℕ):ℤ) = u * PF.base r^k :=
    Slim.shift_cast r k u
  have cast (u v : ℕ) : (↑(Nat.add u v):ℤ) = (u:ℤ)+v := Nat.cast_add u v
  simp only [lower,lowCost,scaledJ,cast,read_mass,maskF hg,maskP hg hu,he,hx,hy]
  rw [add_comm (PF.readCost ..)]
  exact congrArg₂ (·+·) (PF.read_short (b := parityBound) fit hd hj s.p0 hp (PF.outBits_ok d) op)
    (PF.read_short (b := fun _ => 1) fit hd hj s.f0 s.bf (PF.firstBits_ok d) ofi)

lemma single_ok {F P : Series} {r n d j x y p dp f df : ℕ} (s : PF.Feasible F P)
    (fit : PF.Fits r d j 1) (hd : n ≤ d) (hg : d ≤ j) (hj : j ≤ d+n+1) (hu : j < 220)
    (hr : PF.radius j = 0)
    (hx : (x:ℤ) = (PF.encode r n F).val) (hy : (y:ℤ) = (PF.encode r n P).val)
    (hp : reg p dp = PF.encode r d P) (hf : reg f df = PF.encode r d F) :
    singleCheck (lower (r+1) n x y) (r+1) d p dp f df j = false := by
  have hw (i : ℕ) (_ : i ≤ j) : |PF.unitRow j i| ≤ 1 := by rw [PF.unitRow]; split <;> simp
  have e := PF.read_bound fit hw (PF.narrow_keep d P) (PF.narrow_keep d F)
    (PF.keep_const d s.p0) (PF.keep_const d s.f0) (s.pk d) (PF.small_keep s.bf d)
  rw [PF.unit_word] at e
  have h := PF.dual_bound (m := j+1) (d := d) (by omega) (PF.unitRow j) s.p0 s.f0 s.bp s.bf s.log
  have zero : ∑ i ∈ range (j+1), |PF.unitRow j i| * PF.radius i = 0 := by
    simp [PF.unitRow,hr,apply_ite,ite_mul]
  rw [zero,zero_add] at h
  apply Bool.eq_false_iff.mpr
  intro ha
  have he := Int.ofNat_lt.mpr (Nat.blt_eq.mp ha)
  let key (A B : PF.Prefix) := |PF.centered r
    (PF.readLD A.val A.slope (PF.base r ^ j) - PF.readLD B.val B.slope (PF.base r ^ j))|
  have h1 : key (PF.encode r d P) (PF.encode r d F) ≤ ↑(lower (r+1) n x y d j) := by
    rw [lower_ok s fit hd hg hj hu hx hy]
    unfold key PF.encode
    rw [e]
    exact h
  rw [←hp,←hf] at h1
  rw [modgap_abs,slopeJ,slopeJ] at he
  exact not_lt.mpr h1 he

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PF
noncomputable section

/-- Opposite packing orders put the dot product in the middle digit. -/
structure Cross (B v u : ℤ) (n : ℕ) (x y k : ℤ) : Prop where
  size : B * |y| ≤ n*u*B^n
  error : ∃ z : ℤ, B * |B*(x*y)-B^n*(k+B*z)| ≤ (n:ℤ)^2*v*u*B^n

lemma cross_nil (B v u : ℤ) : Cross B v u 0 0 0 0 := by
  exact ⟨by simp,0,by simp⟩

lemma Cross.cons {B v u x y k a b : ℤ} {n : ℕ} (h : Cross B v u n x y k)
    (hB : 0 < B) (ha : |a| ≤ v) (hb : |b| ≤ u) :
    Cross B v u (n+1) (a+B*x) (b*B^n+y) (a*b+k) := by
  have hv := (abs_nonneg a).trans ha
  have hu := (abs_nonneg b).trans hb
  obtain ⟨hs,z,he⟩ := h
  have bp := hB.le
  have h1 : 0 ≤ B^n := by positivity
  constructor
  · rw [Nat.cast_add_one,pow_succ]
    calc
      B * |b*B^n+y| ≤ B * (|b*B^n|+|y|) := mul_le_mul_of_nonneg_left (abs_add_le ..) bp
      _ ≤ B * (u*B^n) + (n:ℤ)*u*B^n := by
        rw [mul_add,abs_mul,abs_of_nonneg h1]
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb h1) bp) hs
      _ ≤ (n+1:ℤ)*u*(B^n*B) := by
        have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ B by omega)
          (show 0 ≤ (n:ℤ)*u*B^n by positivity)
        linarith only [h2]
  refine ⟨z+x*b,?_⟩
  rw [Nat.cast_add_one,pow_succ,show B*((a+B*x)*(b*B^n+y))-B^n*B*(a*b+k+B*(z+x*b)) =
    B*(B*(x*y)-B^n*(k+B*z)) + B*y*a by ring]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) bp)
  rw [mul_add,abs_mul,abs_of_pos hB,abs_mul,abs_mul B,abs_of_pos hB]
  have h2 := mul_le_mul_of_nonneg_left he bp
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul hs ha (abs_nonneg a) (by positivity)) bp
  have h4 : 0 ≤ (n+1:ℤ)*B*v*u*B^n := by positivity
  linarith only [h2,h3,h4]

lemma Cross.nearest_ok {B v u x y k : ℤ} {n : ℕ} (h : Cross B v u n x y k)
    (hB : 0 < B) (hn : 0 < n) (hc : 2*((n:ℤ)^2*v*u) < B) :
    ∃ z : ℤ, nearest (|x| * |y|) (B^(n-1)) = |k + B*z| := by
  obtain ⟨z,he⟩ := h.error
  use z
  apply nearest_exact
  have hh : 2 * |B*(x*y)-B^n*(k+B*z)| < B^n := by
    apply lt_of_mul_lt_mul_left _ hB.le
    rw [mul_left_comm B 2]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℤ) ≤ 2))
    rw [←mul_assoc (2:ℤ)]
    exact mul_lt_mul_of_pos_right hc (by positivity)
  have sp : B^n = B*B^(n-1) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [pow_succ,mul_comm]
  rw [sp,mul_assoc B (B^(n-1)),←mul_sub,abs_mul,abs_of_pos hB,mul_left_comm] at hh
  rw [←abs_mul,←show |B^(n-1)*(k+B*z)| = B^(n-1) * |k+B*z| by rw [abs_mul,abs_of_pos (by positivity : 0 < B^(n-1))]]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub ..) (by decide : (0:ℤ) ≤ 2))
  exact lt_of_mul_lt_mul_left hh hB.le

lemma rdiv_exact (q r n : ℕ) :
    (rdiv q (Nat.mul (r+1) n):ℤ) = nearest q ((PF.base r)^n) := by
  have h : rdiv q (Nat.mul (r+1) n) = Slim.quot q (2^((r+1)*n)) := by
    simp only [rdiv,shiftRight_eq,Slim.quot]
    change (q*2/2^((r+1)*n)+1)/2 = (2*q+2^((r+1)*n))/(2*2^((r+1)*n))
    rw [mul_comm q,← Nat.add_div_right _ (by positivity : 0 < 2^((r+1)*n)),Nat.div_div_eq_div_mul,
      mul_comm _ 2]
  rw [h,Slim.quot_eq,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  rfl

lemma middle {v u x y k : ℤ} {r n q l : ℕ} (h : Cross (PF.base r) v u n x y k)
    (hn : 0 < n) (hc : 2*((n:ℤ)^2*v*u) < PF.base r) (hq : (q:ℤ) = |x|) (hl : (l:ℤ) = |y|) :
    (modgap (r+1) (rdiv (Nat.mul q l) (Nat.mul (r+1) (Nat.sub n 1))) 0:ℤ) ≤ |k| := by
  obtain ⟨z,e⟩ := h.nearest_ok (by unfold PF.base; positivity) hn hc
  have c (w t : ℤ) : |centered r (w + PF.base r*t)| ≤ |w| := by
    rw [centered,add_right_comm,Int.add_mul_emod_self_left]
    exact centered_le r w
  rw [modgap_abs,rdiv_exact,Nat.cast_zero,sub_zero,mN,Nat.cast_mul,hq,hl,show Nat.sub n 1 = n-1 by rfl,e]
  by_cases hv : 0 ≤ k + PF.base r*z
  · rw [abs_of_nonneg hv]
    exact c k z
  rw [abs_of_neg (by omega : k+PF.base r*z < 0),neg_add,←mul_neg]
  simpa using c (-k) (-z)

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset PF
noncomputable section

def gapL (F P : Series) (d j : ℕ) :=
  coeff j (ld (keep d F) - ld (keep d P))

def correctionQ (k : ℕ → ℤ × ℤ) (j : ℕ) := ((k j).1*j)/2

def target (F P : Series) (k : ℕ → ℤ × ℤ) (d j : ℕ) :=
  (gapL F P d j + correctionQ k j) / j

def tol (k : ℕ → ℤ × ℤ) (j : ℕ) := 2 * (((k j).2 + 1)/2)

def payoff (F P : Series) (d : ℕ) := increment d P - increment d F

lemma rounded {j r u e t : ℤ} (hj : 0 < j) (h : |2*j*t-(2*r+u*j)| ≤ j*e) :
    2 * |(r+(u*j)/2)/j - t| ≤ 2*((e+1)/2) := by
  let y := (e+1)/2
  have hy : e ≤ 2*y := by unfold y; omega
  have hg := mul_le_mul_of_nonneg_left hy hj.le
  have le := abs_le.mp h
  have l : 2*((t-y)*j) ≤ 2*r+u*j := by linarith only [hg,le.2]
  have g : 2*r+u*j ≤ 2*((t+y)*j) := by linarith only [hg,le.1]
  have lo : t-y ≤ (r+(u*j)/2)/j := (Int.le_ediv_iff_mul_le hj).mpr (by omega)
  have hi : (r+(u*j)/2)/j < t+y+1 := (Int.ediv_lt_iff_lt_mul hj).mpr (by rw [add_mul]; omega)
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by omega,by omega⟩) (by decide)

lemma target_error {d j : ℕ} {F P : Series} {k : ℕ → ℤ × ℤ}
    (s : Feasible F P) (hd : 11 ≤ d) (hk : Accurate d P F k)
    (hj : good d j = true) :
    2 * |target F P k d j - coeff j (payoff F P d)| ≤ tol k j := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hj
  have h := residue (d := d) (i := j) s (by unfold last at hj; omega)
  have hz : PF.radius j = 0 := (rad_ok _).symm.trans (Slim.radius_zero hj.2)
  rw [hz,mul_zero,zero_add] at h
  unfold target correctionQ tol
  apply rounded (by exact_mod_cast (show 0 < j from hj.1.1))
  rw [hk j hj.1.2]
  simp only [gapL,payoff,map_sub]
  simp only [PF.residual,map_sub] at h
  convert h using 2
  ring

lemma inc_bound {A : Series} (h0 : constantCoeff A = 1)
    (ha : ∀ j, |coeff j A| ≤ 1) {i d : ℕ} (hi : i ≤ 9) :
    |invSquare A d i| ≤ 5120 := by
  rw [invSquare,pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a (recip (keep d A)) * coeff b (recip (keep d A)))]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ _j ∈ range (i+1), (512:ℤ))
  · apply sum_le_sum
    intro t ht
    have h := recip_bound (keep_const d h0) (small_keep ha d)
    rw [abs_mul]
    apply le_trans (mul_le_mul (h t) (h (i-t)) (abs_nonneg _) (by positivity))
    have := mem_range.mp ht
    rw [←pow_add,Nat.add_sub_of_le (by omega)]
    exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hi
  simp
  omega

lemma cor_bound {A : Series} {b : ℕ → ℤ} (h0 : constantCoeff A = 1)
    (ha : ∀ j, |coeff j A| ≤ 1) (hb : ∀ j, b j = 0 ∨ b j = 1) {i d : ℕ}
    (hi : i ≤ last d) : |correction d b (invSquare A d) i| ≤ 51200 := by
  rw [correction]
  split
  · unfold last at hi
    let n := i - 2*(d+1)
    have e : n ≤ 9 := by unfold n; omega
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b := ∑ _j ∈ range (n+1), (5120:ℤ))
    · apply sum_le_sum
      intro t ht
      simp only [PF.ctr]
      split
      · rcases hb (d+1+t/2) with h|h
        · simp [h]
        rw [h,one_mul]
        exact inc_bound h0 ha (by omega)
      simp
    simp
    omega
  simp

lemma score_limit {d j : ℕ} {F P : Series} {k : ℕ → ℤ × ℤ}
    (s : Feasible F P) (hk : Accurate d P F k) (hj : j ≤ last d) :
    |(k j).1| ≤ 102400 := by
  rw [hk j hj]
  have h (i : ℕ) : parityBound i = 0 ∨ parityBound i = 1 := by unfold parityBound; split <;> simp
  have hp (i : ℕ) := (s.bp i).trans (show parityBound i ≤ 1 by rcases h i with he|he <;> omega)
  exact (abs_sub _ _).trans (add_le_add (cor_bound s.p0 hp h hj)
    (cor_bound (b := fun _ => 1) s.f0 s.bf (fun _ => Or.inr rfl) hj))

lemma shift_bound {d j : ℕ} {F P : Series} {k : ℕ → ℤ × ℤ}
    (s : Feasible F P) (hk : Accurate d P F k) (hj : j ≤ last d) (hh : d ≤ 99) :
    |correctionQ k j| ≤ 12000000 := by
  have hu : (j:ℤ) ≤ 210 := by unfold last at hj; omega
  have h := score_limit s hk hj
  have a : |(k j).1*j| ≤ (102400:ℤ)*210 := by
    rw [abs_mul,Int.abs_natCast]
    exact mul_le_mul h hu (by positivity) (by decide)
  rw [abs_le] at a
  rw [correctionQ,abs_le]
  omega

lemma gap_bound {d j : ℕ} {F P : Series} (s : Feasible F P) (hj : j ≤ last d) :
    |gapL F P d j| ≤ 2 * 2^(last d) := by
  rw [gapL,map_sub]
  have hf := ld_bound (keep_const d s.f0) (small_keep s.bf d) j
  have hp := ld_bound (keep_const d s.p0) (s.pk d) j
  have h := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hj
  exact (abs_sub _ _).trans (by omega)

lemma height_large {d : ℕ} (hd : 11 ≤ d) : 12000000 ≤ height (last d) := by
  exact le_trans (by decide : (12000000:ℤ) ≤ 2^33)
    (pow_le_pow_right₀ (by decide) (by unfold last; omega))

lemma target_small {d j : ℕ} {F P : Series} {k : ℕ → ℤ × ℤ}
    (s : Feasible F P) (hk : Accurate d P F k) (hd : 11 ≤ d) (hh : d ≤ 99)
    (hj : j ≤ last d) (hj1 : 1 ≤ j) :
    |target F P k d j| ≤ 3 * height (last d) := by
  have hs := shift_bound s hk hj hh
  have h := gap_bound s hj
  have ht := height_large hd
  unfold height at *
  have bound : |gapL F P d j + correctionQ k j| ≤ 3*2^last d := (abs_add_le ..).trans (by omega)
  have hjp : 0 < (j:ℤ) := by omega
  have e := le_mul_of_one_le_right (by positivity : (0:ℤ) ≤ 3*2^last d) (by omega : (1:ℤ) ≤ j)
  rw [abs_le] at bound
  rw [target,abs_le]
  constructor
  · rw [Int.le_ediv_iff_mul_le hjp,neg_mul]
    omega
  rw [←Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul hjp,add_mul]
  omega

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset PF
noncomputable section

lemma heads_pad (r m : ℕ) : pad (r+1) m = heads r m := by
  rw [←Replay.heads_eq]
  unfold pad repeat1 Replay.heads
  rw [shiftLeft_eq,low_eq,low_eq]
  rfl

lemma half_eq (r : ℕ) : (half (r+1):ℤ) = 2^r := by
  change (unit r:ℤ) = _
  simp [unit_eq]

lemma read_at {n B i : ℕ} {f : ℕ → ℕ} (hb : 0 < B)
    (hs : ∀ t < n, f t < B) (hi : i < n) :
    (B^n + nword B n f) / B^i % B = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [nword_succ,pow_succ',←add_assoc,add_comm (B*B^n),add_assoc,←mul_add]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hs 0 (by omega))]
    | succ i =>
      rw [pow_succ' B i,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hs 0 (by omega)),zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => hs _ (by omega)) (by omega)

lemma nw_lim {n B : ℕ} {f : ℕ → ℕ} (_hb : 0 < B) (hs : ∀ t < n, f t < B) :
    nword B n f < B^n := by
  induction n generalizing f with
  | zero => simp [nword]
  | succ n ih =>
    have h := ih (f := fun j => f (j+1)) (fun j hj => hs _ (by omega))
    have e := Nat.mul_le_mul_left B h
    rw [nword_succ,pow_succ']
    have ht := hs 0 (by omega)
    rw [Nat.succ_eq_add_one,mul_add,mul_one] at e
    omega

lemma padded_word {n r a b : ℕ} {f : ℕ → ℤ} (hs : ∀ i < n, |f i| < 2^r)
    (he : (a:ℤ)-b = word (PF.base r) n f) {i : ℕ} (hi : i < n) :
    let z := Nat.sub (Nat.add a (unit (Nat.mul (r+1) n))) b
    let v := Nat.add z (pad (r+1) n)
    (Nat.land (Nat.shiftRight v (Nat.mul (r+1) i)) (low (r+1)) : ℤ) = f i + 2^r := by
  let g (j : ℕ) := (f j + 2^r).toNat
  have hh : heads r n < (2^(r+1))^n := by
    apply nw_lim (by positivity)
    intro t _
    exact pow_lt_pow_right₀ (by decide : (1:ℕ)<2) (by omega)
  have hg (j : ℕ) (hj : j < n) : g j < 2^(r+1) := by
    have t := abs_lt.mp (hs j hj)
    unfold g
    rw [Int.toNat_lt' (by positivity),Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    omega
  have h := offset_word hs
  change (word (PF.base r) n f + (heads r n:ℤ)) = (nword (2^(r+1)) n g : ℤ) at h
  rw [←he] at h
  have e : a+(2^(r+1))^n-b + heads r n = (2^(r+1))^n + nword (2^(r+1)) n g := by omega
  have l := read_at (by positivity) hg hi
  have t := abs_lt.mp (hs i hi)
  dsimp only
  rw [masked,shiftRight_eq,heads_pad,unit_eq]
  change (((a + (2:ℕ)^((r+1)*n)-b + heads r n) / 2^((r+1)*i) % 2^(r+1) : ℕ):ℤ) = _
  rw [pow_mul,pow_mul,e,l]
  exact Int.toNat_of_nonneg (by omega)

lemma gap_pack {r d h : ℕ} {W : ℤ} {F P : Series} {p dp f df : ℕ}
    (s : Feasible F P) (fit : Fits r d h W) (hw : 1 ≤ W)
    (hp : reg p dp = encode r d P) (hf : reg f df = encode r d F) :
    (round (Nat.shiftLeft df (Nat.mul (r+1) h)) f : ℤ) - round (Nat.shiftLeft dp (Nat.mul (r+1) h)) p =
      word (PF.base r) (h+1) (fun i => gapL F P d (h-i)) := by
  have h1 (i : ℕ) (_ : i ≤ h) : |unitRow h i| ≤ W := by
    rw [unitRow]; split <;> simp <;> omega
  have aux {a b : ℕ} {A : Series} (ha : reg a b = encode r d A)
      (h0 : constantCoeff A = 1) (hb : ∀ i, |coeff i (keep d A)| ≤ 1) :
      (round (Nat.shiftLeft b (Nat.mul (r+1) h)) a:ℤ) =
      word (PF.base r) (h+1) (col (h+1) (unitRow h) (1 + ld (keep d A))) := by
    have hh := plus_pack fit h1 (narrow_keep d A) (keep_const d h0) hb
    rw [unit_word] at hh
    rw [slopeJ]
    change readLD (reg a b).val (reg a b).slope _ = _
    rw [ha]
    exact hh
  rw [aux hf s.f0 (small_keep s.bf d),aux hp s.p0 (s.pk d),word,word,word,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have hu : i ≤ h := by have := mem_range.mp hi; omega
  have head (A : Series) : col (h+1) (unitRow h) A i = coeff (h-i) A := by
    rw [col,sum_eq_single_of_mem h (mem_range.mpr (by omega))]
    · simp [unitRow,hu]
    intro k _ hk
    simp [unitRow,hk]
  rw [←sub_mul,head,head,gapL,map_sub,map_add,map_add]
  ring

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset PF
noncomputable section

lemma inv_packU {r d h : ℕ} {W : ℤ} {w : ℕ → ℤ} {a : Series}
    (fit : Fits r d h W) (hw : ∀ i ≤ h, |w i| ≤ W) (ha : narrow d a)
    (h0 : constantCoeff a = 1) (hf : ∀ i, |coeff i a| ≤ 1) :
    nearest ((base r)^d * word (base r) (h+1) w) (rev (base r) d a) =
    word (base r) (h+1) (col (h+1) w (recip a)) := by
  have hn : narrow d 1 := by intro i hi; simp [coeff_one,show i ≠ 0 by omega]
  have h1 (i : ℕ) : |coeff i (1 : Series)| ≤ height h := by
    have hl : (1:ℤ) ≤ 2^h := one_le_pow₀ (by decide)
    rw [coeff_one,height]
    split <;> simp
    omega
  have hh := one_division (fun i hi => (hw i hi).trans (scale_le (h := h) fit.hw)) ha hn (mul_recip h0) h0 hf h1
    (fun i hi => (recip_bound h0 hf i).trans (pow_le_pow_right₀ (by decide) hi))
    fit.hb fit.he
  simpa only [rev_one] using hh

theorem read_costU {r d h : ℕ} {W : ℤ} {w : ℕ → ℤ} {a : Series} {q : ℕ → ℕ}
    (fit : Fits r d h W) (hw : ∀ i ≤ h, |w i| ≤ W) (ha : narrow d a)
    (h0 : constantCoeff a = 1) (hf : ∀ i, |coeff i a| ≤ 1)
    (hq : ∀ i < h+1, q i = 0 ∨ q i = 1) :
    readCost r (h+1) (selector (2^(r+1)) (h+1) q) (rev (base r) d a)
      ((base r)^d * word (base r) (h+1) w) =
     ∑ i ∈ range (h+1), (q i:ℤ)*|col (h+1) w (recip a) i| := by
  have hi := column_size fit.hw (fun i hi => (hw i hi).trans (scale_le (h := h) fit.hw)) (recip_bound h0 hf)
  rw [readCost,inv_packU fit hw ha h0 hf]
  apply column_mass hq
  · intro i _
    have b := hi i
    have u := fit.hi
    have c := abs_nonneg (col (h+1) w (recip a) i)
    omega
  · refine lt_of_le_of_lt ?_ fit.hs
    rw [←Nat.cast_add_one]
    conv_rhs => rw [←nsmul_eq_mul,←card_range (h+1),←sum_const]
    apply sum_le_sum
    intro i ih
    have hc := hi i
    rcases hq i (mem_range.mp ih) with hq'|hq'
    · rw [hq',Nat.cast_zero,zero_mul]
      exact (abs_nonneg _).trans hc
    · rw [hq',Nat.cast_one,one_mul]
      exact hc

def closeCost (h : Plan) (d p f w : Nat) :=
  let r := h.r
  let n := Nat.add h.high 1
  let mp := Nat.mul (Nat.sub (betaPack r h.high) (betaPack r d)) (low r)
  let mf := Nat.sub (unit (Nat.mul r n)) (unit (Nat.mul r (Nat.add d 1)))
  let v := Nat.shiftLeft (Nat.shiftLeft w (Nat.mul r (Nat.add d 1))) (Nat.mul r d)
  Nat.add (massQ r n mf (round v f)) (massQ r n mp (round v p))

lemma singleMass {r d h : ℕ} {W : ℤ} {w : ℕ → ℤ} {a : Series} {q : ℕ → ℕ}
    (fit : Fits r d h W) (hw : ∀ i ≤ h, |w i| ≤ W)
    (h0 : constantCoeff a = 1) (hf : ∀ i, |coeff i a| ≤ 1)
    (hq : ∀ i, q i = 0 ∨ q i = 1) (hb : ∀ i, |coeff i (a-keep d a)| ≤ q i) :
    |pairing (h+1) w (increment d a)| ≤
      PF.readCost r (h+1) (selector (2^(r+1)) (h+1) q) (encode r d a).val
      ((PF.base r)^d * |word (PF.base r) (h+1) w|) := by
  have e := pairing_mul_le (m := h+1) (g := recip (keep d a)) (w := w) (fun i _ => hb i)
  by_cases hz : 0 ≤ word (PF.base r) (h+1) w
  · rw [abs_of_nonneg hz,encode]
    apply e.trans
    exact (read_costU fit hw (narrow_keep d a) (keep_const d h0) (small_keep hf d) (fun i _ => hq i)).ge
  have g : ∀ i ≤ h, |-(w i)| ≤ W := by simpa using hw
  have ve : word (PF.base r) (h+1) (fun i => -w i) = -word (PF.base r) (h+1) w :=
    by simp [word,neg_mul,sum_neg_distrib]
  have ce (i : ℕ) : col (h+1) (fun j => -w j) (recip (keep d a)) i =
      -col (h+1) w (recip (keep d a)) i := by
    rw [col,col,←sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp
  have re := read_costU (q := q) (w := fun i => -w i) fit g (narrow_keep d a)
    (keep_const d h0) (small_keep hf d) (fun i _ => hq i)
  simp only [ve,ce,abs_neg] at re
  rw [abs_of_neg (lt_of_not_ge hz)]
  exact e.trans re.ge

set_option maxHeartbeats 250000 in
lemma close_ok {r d h p f x : ℕ} {F P : Series} {plan : Plan} {W : ℤ} {w : ℕ → ℤ}
    (s : Feasible F P) (fit : Fits r d h W) (hw : ∀ i ≤ h, |w i| ≤ W) (hu : h < 220)
    (hr : plan.r = r+1) (hh : plan.high = h)
    (hp : (p:ℤ) = (encode r d P).val) (hf : (f:ℤ) = (encode r d F).val)
    (hx : (x:ℤ)*(PF.base r)^(d+1) = |word (PF.base r) (h+1) w|) :
    |pairing (h+1) w (payoff F P d)| ≤ (closeCost plan d p f x:ℤ) := by
  have ps (i : ℕ) := (s.bp i).trans (show parityBound i ≤ 1 by unfold parityBound; split <;> simp)
  have op (i : ℕ) : |coeff i (P-keep d P)| ≤ (outBits d i:ℤ) := by
    rw [map_sub,keep_coeff,outBits]
    split
    · simp
    rw [sub_zero]
    exact (s.bp i).trans (Int.self_le_toNat _)
  have ofi (i : ℕ) : |coeff i (F-keep d F)| ≤ (firstBits d i:ℤ) := by
    rw [map_sub,keep_coeff,firstBits]
    split
    · simp
    simpa using s.bf i
  have eq : ((Nat.shiftLeft x (Nat.mul (r+1) (Nat.add d 1)):ℕ):ℤ) = |word (PF.base r) (h+1) w| :=
    (Slim.shift_cast r (d+1) x).trans hx
  have cast (u v : ℕ) : (↑(Nat.add u v):ℤ) = (u:ℤ)+v := Nat.cast_add u v
  unfold closeCost
  dsimp only
  rw [hr,hh,cast]
  have en : Nat.add h 1 = h+1 := rfl
  have ed : Nat.add d 1 = d+1 := rfl
  rw [ed] at eq
  rw [en,ed,maskF fit.hd,maskP fit.hd hu]
  rw [read_mass,read_mass,eq,hp,hf]
  rw [payoff,pairing_sub,add_comm (PF.readCost ..)]
  exact (abs_sub _ _).trans (add_le_add (singleMass fit hw s.p0 ps (outBits_ok d) op)
    (singleMass fit hw s.f0 s.bf (firstBits_ok d) ofi))

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset PF
noncomputable section

def rhsN (h : Plan) (u : Nat) :=
  let z := (h.score u).1
  ((half h.r : Int) * (u-1:Nat) + (z*u)/2).toNat

def revN (h : Plan) (slope : Nat) (rs : List Nat) : Nat :=
  let r := h.r
  let a := Nat.add slope (pad r (Nat.add h.high 1))
  List.rec (motive := fun _ => Nat) 0 (fun u js tail =>
    let t := Nat.land (Nat.shiftRight a (Nat.mul r (Nat.sub h.high u))) (low r)
    Nat.add tail (Nat.shiftLeft (Nat.div (Nat.add t (rhsN h u)) u) (Nat.mul r js.length))) rs

def packedL (h : Plan) (f df p dp : Nat) :=
  let r := h.r
  let u := Nat.mul r h.high
  Nat.sub (Nat.add (round (Nat.shiftLeft df u) f) (unit (Nat.add u r))) (round (Nat.shiftLeft dp u) p)

def makeN (h : Plan) (f df p dp : Nat) :=
  revN h (packedL h f df p dp) h.rows

def inRange (d j : ℕ) := d < j ∧ good d j = true

lemma validRows {d : ℕ} (hd : 11 ≤ d) (hh : d ≤ 99) :
    0 < (which d).length ∧ (which d).length ≤ 32 ∧ ∀ j ∈ which d, inRange d j := by
  have h : (List.range 100).all (fun t => decide (t < 11) ||
      (decide (0 < (which t).length) && (which t).all (fun j => decide (t < j)))) = true := by decide +kernel
  have e := List.all_eq_true.mp h d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true] at e
  have g := e.resolve_left (by omega)
  have t := indices hd hh
  exact ⟨g.1,t.1,fun j hj => ⟨g.2 j hj,t.2.1 j hj⟩⟩

lemma inRange.high {d j : ℕ} (h : inRange d j) : j ≤ last d := by
  have t := h.2
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at t
  exact t.1.2

lemma extra_space {d h r : ℕ} {W : ℤ} (fit : Fits r d h W) (hw : 1 ≤ W) :
    2 * height h < 2^r := by
  have hs := hw.trans (scale_le (h := h) fit.hw)
  have hh : 0 ≤ height h := by unfold height; positivity
  have hu : height h ≤ size h W := by
    apply (le_mul_of_one_le_left hh hs).trans
    exact le_mul_of_one_le_left (by positivity) (by simp)
  exact (mul_le_mul_of_nonneg_left hu (by decide : (0:ℤ) ≤ 2)).trans_lt fit.hi

lemma pad_plus (r n : ℕ) :
    (pad (r+1) (n+1):ℤ) = (pad (r+1) n:ℤ) + 2^r * (PF.base r)^n := by
  rw [heads_pad,heads_pad,heads,heads,nword,nword,sum_range_succ]
  simp [PF.base]

lemma correct_rhs {F P : Series} {r d j : ℕ} {h : Plan}
    (s : Feasible F P) (hk : Accurate d P F h.score) (hr : h.r = r+1)
    (hl : 12000000 ≤ (2:ℤ)^r) (hd : 11 ≤ d) (hh : d ≤ 99) (hj : inRange d j) :
    (rhsN h j : ℤ) = 2^r * ((j:ℤ)-1) + correctionQ h.score j := by
  have hs := abs_le.mp (shift_bound s hk hj.high hh)
  have hu := hj.1
  have hn := le_mul_of_one_le_right (by positivity : (0:ℤ) ≤ 2^r) (by omega : (1:ℤ) ≤ (j:ℤ)-1)
  unfold rhsN
  dsimp only
  rw [hr,half_eq,Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
  exact Int.toNat_of_nonneg (by unfold correctionQ at *; omega)

lemma biased {x y j : ℕ} {a c v : ℤ} (hj : 0 < j) (hx : (x:ℤ) = a + v)
    (hy : (y:ℤ) = v*((j:ℤ)-1) + c) :
    (Nat.div (Nat.add x y) j:ℤ) = (a+c)/j + v := by
  change (↑((x+y)/j:ℕ):ℤ) = _
  rw [Int.natCast_ediv,Nat.cast_add,hx,hy,
    show a+v+(v*((j:ℤ)-1)+c)=a+c+v*j by ring,
    Int.add_mul_ediv_right _ _ (by omega : (j:ℤ) ≠ 0)]

def readings (B : ℤ) (g : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | j::js => g j * B^js.length + readings B g js

lemma rev_ok {F P : Series} {r d p dp f df : ℕ} {h : Plan} {W : ℤ}
    (s : Feasible F P) (hk : Accurate d P F h.score) (hr : h.r = r+1)
    (ht : h.high = last d) (fit : Fits r d (last d) W) (hw : 1 ≤ W)
    (hd : 11 ≤ d) (hh : d ≤ 99) (hp : reg p dp = encode r d P) (hf : reg f df = encode r d F)
    (js : List ℕ) (hj : ∀ i ∈ js, inRange d i) :
    (revN h (packedL h f df p dp) js:ℤ) - pad (r+1) js.length =
      readings (PF.base r) (target F P h.score d) js := by
  have hu := extra_space fit hw
  have hl : 12000000 ≤ (2:ℤ)^r := by have := height_large hd; omega
  have hs (i : ℕ) (_ : i < last d + 1) : |gapL F P d (last d-i)| < (2:ℤ)^r :=
    (gap_bound s (Nat.sub_le _ _)).trans_lt hu
  induction js with
  | nil => simp [revN,heads_pad,heads,nword,readings]
  | cons j js ih =>
    let z := packedL h f df p dp
    let x := Nat.land (Nat.shiftRight (Nat.add z (pad h.r (Nat.add h.high 1)))
      (Nat.mul h.r (Nat.sub h.high j))) (low h.r)
    have he := hj j (by simp)
    have hx : (x:ℤ) = gapL F P d j + 2^r := by
      have e := padded_word (i := last d - j) hs (gap_pack s fit hw hp hf) (by omega)
      rw [Nat.sub_sub_self he.high] at e
      unfold x z packedL
      dsimp only
      rw [hr,ht,aN (Nat.mul _ _),mN (r+1) (last d),←Nat.mul_succ]
      exact e
    have hv := biased (show 0 < j from Nat.zero_lt_of_lt he.1) hx (correct_rhs s hk hr hl hd hh he)
    change ((↑(revN h z js + Nat.shiftLeft (Nat.div (Nat.add x (rhsN h j)) j)
        (Nat.mul h.r js.length) : ℕ):ℤ) - pad (r+1) (js.length+1)) = _
    rw [Nat.cast_add,hr,show ∀ t : ℕ, ((Nat.shiftLeft t (Nat.mul (r+1) js.length):ℕ):ℤ) =
         (t:ℤ) * (PF.base r)^js.length from fun t => Slim.shift_cast r js.length t,
        pad_plus,hv,readings]
    have ih' := ih (fun u hm => hj u (by simp [hm]))
    rw [←ih']
    unfold z target
    ring

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset PF
noncomputable section

def unitPair (h : Plan) (j ix : Nat) :=
  Nat.add (unit (Nat.mul h.r (Nat.sub j h.bot))) (unit (Nat.mul h.r (Nat.add h.w ix)))

def item (h : Plan) (b t ix : Nat) :=
  Nat.land (Nat.shiftRight t (Nat.mul h.gap ix)) (low b)

def slotP (h : Plan) (b t : Nat) (js : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun j tail go =>
    let ix := Nat.sub h.m (Nat.add tail.length 1)
    Nat.add (Nat.mul (item h b t ix) (unitPair h j ix)) go) js

def shadow (h : Plan) (b : Nat) (js : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun j tail go =>
    let ix := Nat.sub h.m (Nat.add tail.length 1)
    Nat.add (Nat.mul (half b) (unitPair h j ix)) go) js

def both (h : Plan) (x : ℕ → ℕ) (js : List ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun j tail go =>
    let ix := Nat.sub h.m (Nat.add tail.length 1)
    Nat.add (Nat.mul (x ix) (unitPair h j ix)) go) js

def lowerPack (h : Plan) (B : ℕ) (x : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | j::js => x (h.m - (js.length+1)) * B^(j-h.bot) + lowerPack h B x js

def upperPack (h : Plan) (B : ℕ) (x : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | _::js => x (h.m - (js.length+1)) + B * upperPack h B x js

lemma splitPack (h : Plan) (x : ℕ → ℕ) (js : List ℕ) (hn : js.length ≤ h.m) :
    let B := 2^h.r
    both h x js = lowerPack h B x js + B^h.w * (B^(h.m-js.length)*upperPack h B x js) := by
  dsimp only
  induction js with
  | nil => simp [both,lowerPack,upperPack]
  | cons j js ih =>
    rw [List.length_cons] at hn
    have e : h.m-js.length = h.m-(js.length+1)+1 := by omega
    change x (h.m-(js.length+1))*unitPair h j (h.m-(js.length+1)) + both h x js = _
    rw [ih (by omega),unitPair,aN,unit_eq,unit_eq,mN,mN,pow_mul,pow_mul,lowerPack,upperPack,
      List.length_cons,e,pow_succ,show Nat.add h.w _=h.w+(h.m-(js.length+1)) by rfl,pow_add]
    change x _ * ((2^h.r)^(j-h.bot)+_) + _ = _
    ring

lemma low_limit {h : Plan} {b d : ℕ} {x : ℕ → ℕ}
    (hd : h.bot = d+1) (hw : h.w = d+11) (hx : ∀ i, x i ≤ 2^b)
    (js : List ℕ) (hj : ∀ j ∈ js, inRange d j) :
    lowerPack h (2^h.r) x js ≤ js.length * 2^b * (2^h.r)^(h.w-1) := by
  induction js with
  | nil => simp [lowerPack]
  | cons j js ih =>
    have hh := (hj j (by simp)).high
    unfold last at hh
    have hs : (2^h.r:ℕ)^(j-h.bot) ≤ (2^h.r)^(h.w-1) :=
      Nat.pow_le_pow_right (by positivity) (by omega)
    rw [lowerPack,List.length_cons,add_mul,one_mul,add_mul,add_comm (js.length*2^b*_)]
    exact Nat.add_le_add (Nat.mul_le_mul (hx _) hs) (ih fun u hu => hj u (by simp [hu]))

lemma cuts {h : Plan} {b d : ℕ} {x : ℕ → ℕ}
    (hd : h.bot = d+1) (hw : h.w = d+11) (hn : h.m = h.rows.length)
    (hl : h.rows.length ≤ 32) (hx : ∀ i, x i ≤ 2^b) (hs : 32 * (2:ℕ)^b < 2^h.r)
    (hj : ∀ j ∈ h.rows, inRange d j) :
    let a := both h x h.rows
    let s := Nat.mul h.r h.w
    Nat.land a (low s) = lowerPack h (2^h.r) x h.rows ∧
    Nat.shiftRight a s = upperPack h (2^h.r) x h.rows := by
  have ht : lowerPack h (2^h.r) x h.rows < (2^h.r)^h.w := by
    apply (low_limit hd hw hx h.rows hj).trans_lt
    have h1 := (Nat.mul_le_mul_right (2^b) hl).trans_lt hs
    have h2 := Nat.mul_lt_mul_of_pos_right h1 (by positivity : 0 < (2^h.r:ℕ)^(h.w-1))
    rwa [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ h.w)] at h2
  dsimp only
  rw [masked,shiftRight_eq,splitPack _ _ _ hn.ge,mN,pow_mul,hn,Nat.sub_self,pow_zero,one_mul,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ht,zero_add]
  exact ⟨rfl,rfl⟩

def qval (h : Plan) (b t i : ℕ) : ℤ := item h b t i - (half b:ℤ)

def weights (h : Plan) (b t : ℕ) : List ℕ → ℕ → ℤ
  | [],_ => 0
  | j::js,i => qval h b t (h.m-(js.length+1)) * unitRow j i + weights h b t js i

lemma item_size (h : Plan) (b t i : ℕ) : item h b t i ≤ 2^b := by
  rw [item,masked]
  exact (Nat.mod_lt _ (by positivity)).le

lemma half_size (b : ℕ) : half b ≤ 2^b := by
  rw [half,unit_eq]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

lemma qval_size (h : Plan) (b t i : ℕ) : |qval h b t i| ≤ (2:ℤ)^b := by
  have hc : ((2^b:ℕ):ℤ) = 2^b := by simp
  rw [qval,abs_le,←hc]
  have := item_size h b t i
  have := half_size b
  omega

lemma weights_size (h : Plan) (b t : ℕ) (js : List ℕ) (i : ℕ) :
    |weights h b t js i| ≤ js.length * (2:ℤ)^b := by
  induction js with
  | nil => simp [weights]
  | cons j js ih =>
    rw [weights,List.length_cons,Nat.cast_add_one,add_mul,one_mul,add_comm (_ * (2:ℤ)^b)]
    apply (abs_add_le _ _).trans
    apply add_le_add _ ih
    rw [unitRow]
    split
    · rw [mul_one]
      exact qval_size _ _ _ _
    simp

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset PF
noncomputable section

lemma point_sum (m j : ℕ) (f g : ℕ → ℤ) (q : ℤ) (hj : j ≤ m) :
    ∑ i ∈ range (m+1), (q*unitRow j i+g i)*f i =
      q*f j + ∑ i ∈ range (m+1), g i * f i := by
  simp [add_mul,sum_add_distrib,unitRow,hj]

lemma lower_sub {h : Plan} {d r : ℕ} (hd : h.bot = d+1) (b t : ℕ) (js : List ℕ)
    (hj : ∀ i ∈ js, inRange d i) :
    ((lowerPack h (2^(r+1)) (item h b t) js:ℤ) - lowerPack h (2^(r+1)) (fun _ => half b) js) *
      (PF.base r)^(d+1) = word (PF.base r) (last d+1) (weights h b t js) := by
  induction js with
  | nil => simp [lowerPack,word,weights]
  | cons j js ih =>
    have he := hj j (by simp)
    have hu := he.1
    have hw : word (PF.base r) (last d+1) (weights h b t (j::js)) =
        qval h b t (h.m-(js.length+1)) * (PF.base r)^j +
        word (PF.base r) (last d+1) (weights h b t js) := by
      simp only [word,weights]
      exact point_sum _ j (fun i => (PF.base r)^i) _ _ he.high
    have ih' := ih (fun u hm => hj u (by simp [hm]))
    rw [hw,←ih',lowerPack,lowerPack,hd,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    have eh : (↑((2^(r+1))^(j-(d+1)):ℕ):ℤ) * (PF.base r)^(d+1) = (PF.base r)^j := by
      simp only [Nat.cast_pow,Nat.cast_ofNat,PF.base,←pow_add,Nat.sub_add_cancel hu]
    rw [qval,←eh]
    ring

def bigX (h : Plan) (r b t : ℕ) (js : List ℕ) : ℤ :=
  (upperPack h (2^(r+1)) (item h b t) js:ℤ) - upperPack h (2^(r+1)) (fun _ => half b) js

lemma big_succ (h : Plan) (r b t j : ℕ) (js : List ℕ) :
    bigX h r b t (j::js) =
      qval h b t (h.m-(js.length+1)) + PF.base r * bigX h r b t js := by
  simp only [bigX,upperPack,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,qval,PF.base]
  ring

def rawPair (h : Plan) (b t : ℕ) :=
  let a := slotP h b t h.rows
  let z := shadow h b h.rows
  let s := Nat.mul h.r h.w
  (delta (Nat.land a (low s)) (Nat.land z (low s)),delta (Nat.shiftRight a s) (Nat.shiftRight z s))

lemma split_ok {h : Plan} {b d r : ℕ} (t : ℕ)
    (hr : h.r = r+1) (hd : h.bot = d+1) (hw : h.w = d+11) (hn : h.m = h.rows.length)
    (hl : h.rows.length ≤ 32) (hs : 32 * (2:ℕ)^b < 2^h.r)
    (hj : ∀ j ∈ h.rows, inRange d j) :
    ((rawPair h b t).1:ℤ)*(PF.base r)^(d+1) =
      |word (PF.base r) (last d+1) (weights h b t h.rows)| ∧
    ((rawPair h b t).2:ℤ) = |bigX h r b t h.rows| := by
  have y := cuts hd hw hn hl (item_size h b t) hs hj
  have z := cuts hd hw hn hl (x := fun _ => half b) (fun _ => half_size b) hs hj
  have ha : slotP h b t h.rows = both h (item h b t) h.rows := rfl
  have hz : shadow h b h.rows = both h (fun _ => half b) h.rows := rfl
  unfold rawPair
  dsimp only
  rw [ha,hz,deq,deq,y.1,y.2,z.1,z.2,hr,←lower_sub hd b t h.rows hj,abs_mul,
    abs_of_pos (show 0 < PF.base r^(d+1) by unfold PF.base; positivity)]
  exact ⟨rfl,rfl⟩

def dot (h : Plan) (b t : ℕ) (g : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | j::js => qval h b t (h.m-(js.length+1)) * g j + dot h b t g js

lemma dot_cross {h : Plan} {g : ℕ → ℤ} {d : ℕ} (b t r : ℕ) (js : List ℕ)
    (hj : ∀ i ∈ js, inRange d i) (hg : ∀ i, inRange d i → |g i| ≤ 3 * height (last d)) :
    Cross (PF.base r) (2^b) (3*height (last d)) js.length (bigX h r b t js)
      (readings (PF.base r) g js) (dot h b t g js) := by
  induction js with
  | nil => simpa [bigX,upperPack,readings,dot] using cross_nil (PF.base r) (2^b) (3*height (last d))
  | cons j js ih =>
    rw [List.length_cons,big_succ,readings,dot]
    exact (ih (fun i hi => hj i (by simp [hi]))).cons (by unfold PF.base; positivity)
      (qval_size _ _ _ _) (hg j (hj j (by simp)))

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset PF
noncomputable section

def fee (h : Plan) (j : Nat) :=
  Nat.mul 2 (Nat.div (Nat.add (h.score j).2.toNat 1) 2)

def charges (h : Plan) (b t : Nat) (js : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun j tail go =>
    if Nat.blt (Nat.sub h.high 10) j then
      let ix := Nat.sub h.m (Nat.add tail.length 1)
      Nat.add (Nat.mul (delta (item h b t ix) (half b)) (fee h j)) go
    else go) js

lemma fee_eq {F P : Series} {d j : ℕ} {h : Plan}
    (hk : Accurate d P F h.score) (hj : j ≤ last d) :
    (fee h j:ℤ) = tol h.score j := by
  have hn : 0 ≤ (h.score j).2 := by rw [hk j hj]; exact allowance_pos ..
  change (↑(2*(((h.score j).2.toNat + 1)/2):ℕ):ℤ) = _
  rw [Nat.cast_mul,Int.natCast_ediv,Nat.cast_add,Int.toNat_of_nonneg hn]
  rfl

lemma drop_eq {h : Plan} (b t : ℕ) (js : List ℕ) :
    charges h b t (js.dropWhile (fun j => Nat.ble (Nat.add 10 j) h.high)) = charges h b t js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.dropWhile_cons]
    split
    · rename_i he
      have ht : Nat.blt (Nat.sub h.high 10) j ≠ true := by
        rw [Nat.ble_eq,aN] at he
        rw [ne_eq,Nat.blt_eq]
        change ¬ h.high - 10 < j
        omega
      rw [ih]
      simp only [charges,if_neg ht]
    rfl

lemma charges_cons {F P : Series} {h : Plan} {d j : ℕ}
    (hk : Accurate d P F h.score) (hh : h.high = last d) (hj : inRange d j)
    (b t : ℕ) (js : List ℕ) :
    (charges h b t (j::js):ℤ) =
      |qval h b t (h.m-(js.length+1))| * tol h.score j + charges h b t js := by
  let ix := h.m-(js.length+1)
  change (↑(if Nat.blt (Nat.sub h.high 10) j then
      delta (item h b t ix) (half b) * fee h j + charges h b t js else charges h b t js):ℤ) = _
  split
  · rw [Nat.cast_add,Nat.cast_mul,deq,fee_eq hk hj.high]
    rfl
  rename_i he
  rw [Nat.blt_eq,hh] at he
  change ¬ last d - 10 < j at he
  have hs : ¬ 2*(d+1) ≤ j := by unfold last at he; omega
  have hc : tol h.score j = 0 := by
    simp [tol,hk j hj.high,allowance,uncertainty,hs]
  rw [hc,mul_zero,zero_add]

lemma dot_bound {F P : Series} {h : Plan} {d : ℕ} (s : Feasible F P)
    (hk : Accurate d P F h.score) (hh : h.high = last d) (hd : 11 ≤ d)
    (b t : ℕ) (js : List ℕ) (hj : ∀ j ∈ js, inRange d j) :
    2 * |dot h b t (target F P h.score d) js -
      pairing (last d+1) (weights h b t js) (payoff F P d)| ≤ charges h b t js := by
  induction js with
  | nil => simp [dot,pairing,weights,charges]
  | cons j js ih =>
    have he := hj j (by simp)
    let q := qval h b t (h.m-(js.length+1))
    let v := target F P h.score d
    let w := payoff F P d
    have ep : pairing (last d+1) (weights h b t (j::js)) w =
        q*coeff j w + pairing (last d+1) (weights h b t js) w := by
      simp only [pairing,weights]
      exact point_sum _ j (fun i => coeff i w) _ _ he.high
    have em : 2 * |q*(v j-coeff j w)| ≤ |q| * tol h.score j := by
      rw [abs_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (target_error s hd hk he.2) (abs_nonneg q)
    have u := ih (fun i hi => hj i (by simp [hi]))
    rw [dot,ep,charges_cons hk hh he]
    rw [show q*v j + dot h b t v js - (q*coeff j w + pairing (last d+1) (weights h b t js) w) =
      q*(v j-coeff j w) + (dot h b t v js - pairing (last d+1) (weights h b t js) w) by ring]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by decide : (0:ℤ) ≤ 2))
    rw [mul_add]
    exact add_le_add em u

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset PF
noncomputable section

def newCost (h : Plan) (b d f p y t : Nat) :=
  let r := h.r
  let s := Nat.mul r h.w
  let a := slotP h b t h.rows
  let z := shadow h b h.rows
  let w := delta (Nat.land a (low s)) (Nat.land z (low s))
  let q := delta (Nat.shiftRight a s) (Nat.shiftRight z s)
  let l := delta y (pad r h.m)
  let v := modgap r (rdiv (Nat.mul q l) (Nat.mul r (Nat.sub h.m 1))) 0
  Nat.blt (Nat.add (charges h b t (h.rows.dropWhile (fun j => Nat.ble (Nat.add 10 j) h.high))) (Nat.mul (closeCost h d p f w) 2)) (Nat.mul 2 v)

def fullN (r u b d p dp f df : Nat) (s : List (Nat × Nat)) (k : Nat → Int × Int) (ss : Nat) :=
  let h := mPlan (makePlan r d k)
  let g := makePlan u d k
  let z := inverseM h g (Nat.mul u ss) (back ss s)
  let y := makeN h f df p dp
  let v := timesM h z y
  let t := scaleVector h b z.2 v
  newCost h b d f p y t

lemma bounds {r d m b : ℕ} (fit : Fits r d (last d) (32*2^b))
    (hd : 11 ≤ d) (hl : m ≤ 32) :
    32*(2:ℕ)^b < 2^(r+1) ∧
    2*((m:ℤ)^2 * 2^b * (3*height (last d))) < PF.base r := by
  have e : 2*size (last d) (32*2^b) < PF.base r :=
    fit.hi.trans (pow_lt_pow_right₀ (by decide) (by omega))
  have hm : (m:ℤ) ≤ (last d:ℤ)+1 := by unfold last; omega
  have hh : 1 ≤ height (last d) := one_le_pow₀ (by decide)
  have hs : 0 < height (last d) := by omega
  constructor
  · have hn : (32:ℤ)*2^b < PF.base r := by
      have he : (32:ℤ)*2^b ≤ scale (last d) (32*2^b) := scale_le fit.hw
      have hq : 0 ≤ scale (last d) (32*2^b) := fit.hw.trans he
      have ht := he.trans (le_mul_of_one_le_right hq hh)
      have hz : (32:ℤ)*2^b ≤ size (last d) (32*2^b) := ht.trans
        (le_mul_of_one_le_left (mul_nonneg hq hs.le) (by simp))
      exact hz.trans_lt ((le_mul_of_one_le_left (fit.hw.trans hz) (by decide : (1:ℤ) ≤ 2)).trans_lt e)
    unfold PF.base at hn
    exact_mod_cast hn
  apply lt_of_le_of_lt _ e
  have hq : (m:ℤ)^2 * 3 ≤ ((last d:ℤ)+1)^2*32 :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hm 2) (by decide) (by decide) (by positivity)
  have eq := mul_le_mul_of_nonneg_right hq (by positivity : (0:ℤ) ≤ 2*2^b*height (last d))
  unfold size scale
  linarith only [eq]

lemma finish_test {r d b p dp f df t : ℕ} {F P : Series} {h : Plan}
    (s : Feasible F P) (fit : Fits r d (last d) (32*2^b))
    (hd : 11 ≤ d) (hh : d ≤ 99) (hk : Accurate d P F h.score)
    (hp : reg p dp = encode r d P) (hf : reg f df = encode r d F)
    (hr : h.r = r+1) (ht : h.high = last d) (hm : h.m = h.rows.length)
    (hj : h.rows = which d) (hb : h.bot = d+1) (hw : h.w = d+11) :
    newCost h b d f p (makeN h f df p dp) t = false := by
  have ha : 0 < h.rows.length ∧ h.rows.length ≤ 32 ∧ ∀ j ∈ h.rows, inRange d j := by
    rw [hj]
    exact validRows hd hh
  obtain ⟨hl,hs,hi⟩ := ha
  obtain ⟨lowLim,dotLim⟩ := bounds fit hd hs
  have h1 : 1 ≤ (32:ℤ)*2^b := by have := one_le_pow₀ (n := b) (by decide : (1:ℤ)≤2); omega
  rw [←hr] at lowLim
  have hpair := split_ok t hr hb hw hm hs lowLim hi
  have wz (i : ℕ) (_ : i ≤ last d) : |weights h b t h.rows i| ≤ (32:ℤ)*2^b :=
    (weights_size h b t h.rows i).trans
      (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hs) (by positivity))
  have cost := close_ok (plan := h) s fit wz (by unfold last; omega)
    hr ht (p := p) (f := f) (congrArg PF.Prefix.val hp) (congrArg PF.Prefix.val hf) hpair.1
  have ey : (delta (makeN h f df p dp) (pad h.r h.m):ℤ) =
        |readings (PF.base r) (target F P h.score d) h.rows| := by
    rw [deq,hr,hm,makeN,rev_ok s hk hr ht fit h1 hd hh hp hf h.rows hi]
  have c := dot_cross (h := h) (g := target F P h.score d) b t r h.rows hi
    (fun _ he => target_small s hk hd hh he.high (Nat.zero_lt_of_lt he.1))
  have v := middle c hl dotLim hpair.2 ey
  have u := dot_bound s hk ht hd b t h.rows hi
  have pr : 2 * |dot h b t (target F P h.score d) h.rows| ≤
        (charges h b t h.rows:ℤ) + 2*closeCost h d p f (rawPair h b t).1 := by
    have l := abs_sub_abs_le_abs_sub (dot h b t (target F P h.score d) h.rows)
      (pairing (last d+1) (weights h b t h.rows) (payoff F P d))
    omega
  apply Bool.eq_false_iff.mpr
  intro hg
  let z := delta (makeN h f df p dp) (pad h.r h.m)
  let a := rawPair h b t
  let l := charges h b t (h.rows.dropWhile (fun j => Nat.ble (Nat.add 10 j) h.high))
  have hlt := Nat.blt_eq.mp hg
  change (l + closeCost h d p f a.1 * 2) <
    2 * modgap h.r (rdiv (Nat.mul a.2 z) (Nat.mul h.r (Nat.sub h.m 1))) 0 at hlt
  unfold l at hlt
  rw [drop_eq,hr,hm] at hlt
  have e := Int.ofNat_lt.mpr hlt
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at e
  unfold a z at e
  omega

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Replay
noncomputable section

def linearPack (g h : Plan) (b t : Nat) (js : List Nat) :=
  List.rec (motive := fun _ => Nat) 0 (fun j tail v =>
    let i := Nat.sub h.m (Nat.add tail.length 1)
    Nat.add v (Nat.shiftLeft (item h b t i) (Nat.mul g.r (Nat.sub j g.bot)))) js

def colScale (u x : Nat) :=
  let part := fun i => Nat.shiftLeft (Nat.shiftRight x (Nat.mul u i)) (Nat.mul u i)
  Nat.add (Nat.add x (part 2)) (Nat.add (Nat.mul 2 (part 7)) (Nat.mul 4 (part 26)))

def positiveLanes (r w s : Nat) :=
  let y := Nat.add s (pad r w)
  let k := Nat.land y (pad r w)
  Nat.sub (Nat.land y (Nat.mul (Nat.shiftRight k (Nat.sub r 1)) (low r))) k

def flow (g : Plan) (c mask t a : Nat) :=
  let u := g.r
  let w := g.w
  let len := Nat.mul u w
  let n := unit len
  let v := Nat.shiftLeft mask (Nat.sub u 1)
  let x := Nat.land (Nat.add (round t a) (pad u w)) (Nat.mul mask (low u))
  let z := Nat.land (Nat.sub (Nat.add (Nat.mul 16 n) (colScale u x)) (colScale u v)) (low len)
  let p := positiveLanes u w (Nat.sub (Nat.add n z) c)
  let m := positiveLanes u w (Nat.sub (Nat.mul 2 n) (Nat.add z c))
  let q := Nat.sub (Nat.add n p) m
  let rev := flips u w (round (unit (Nat.mul u (Nat.sub g.high 1))) a)
  Nat.mul (Nat.sub (Nat.add n rev) (half len)) q

def growY (g h : Plan) (s : Nat) :=
  let r := h.r
  let u := g.r
  let z := Nat.add s (pad u g.w)
  let bias := Nat.sub (half r) (half u)
  List.rec (motive := fun _ => Nat) 0 (fun j js v =>
    let pos := Nat.mul u (Nat.sub j g.bot)
    let x := Nat.land (Nat.shiftRight z pos) (low u)
    Nat.add v (Nat.shiftLeft (Nat.add x bias) (Nat.mul r js.length))) h.rows

def adjustT (h : Plan) (b det z : Nat) :=
  let m := Nat.add (Nat.mul 2 h.r) 8
  let h0 := Nat.shiftLeft (repeat1 h.gap h.m) (Nat.sub (Nat.add m b) 1)
  let h1 := Nat.shiftLeft (repeat1 h.gap h.m) (Nat.sub m 1)
  Nat.shiftRight (Nat.add (Nat.mul (round (unit m) det) z) (Nat.add h0 h1)) m

def slotBase (g : Plan) :=
  List.rec (motive := fun _ => Nat) 0 (fun j _ v =>
    Nat.add v (unit (Nat.mul g.r (Nat.sub j g.bot)))) g.rows

def relaxT (g h : Plan) (b d af ap c : Nat) (z : Nat × Nat) (t : Nat) :=
  let u := g.r
  let w := repeat1 u g.w
  let q := linearPack g h b t h.rows
  let a := Nat.shiftLeft (Nat.shiftRight (betaPack u g.high) (Nat.mul u g.bot)) (Nat.sub b 1)
  let s := Nat.shiftLeft (delta q (Nat.mul (half b) (slotBase g))) (Nat.mul u d)
  let x := flow g (Nat.mul c w) w s af
  let y := flow g (Nat.mul c w) (Nat.shiftRight a (Nat.sub b 1)) s ap
  adjustT h b z.2 (timesM h z (growY g h (Nat.add x y)))

def threshold (b a : Nat) :=
  let s := Nat.land (Nat.shiftRight 0x87126534 (Nat.mul 4 (Nat.land a 7))) 15
  Nat.shiftLeft s (Nat.sub b 19)

def propose (h g : Plan) (b d af ap y n : Nat) :=
  let z := solve h (pre h g af ap)
  let t := scaleVector h b z.2 (timesM h z y)
  let k := Nat.add 1 (Nat.shiftRight n 3)
  Nat.rec (motive := fun _ => Nat) t (fun j q =>
    let c := Nat.shiftRight (Nat.mul (threshold b n) (Nat.pow 3 j)) (Nat.mul 2 j)
    relaxT g h b d af ap c z q) k

def boostTest (r u b d p dp f df af ap : Nat) (k : Nat → Int × Int) (n : Nat) :=
  let h := mPlan (makePlan r d k)
  let g := makePlan u d k
  let y := makeN h f df p dp
  newCost h b d f p y (propose h g b d af ap y n)

def bonusKey (z : Nat) :=
  if Nat.beq (Nat.land z 3) 3 then Nat.land (Nat.shiftRight z 2) 31 else 0

def bonusEnd (z : Nat) :=
  let a := Nat.land z 3
  if Nat.beq a 3 then Nat.shiftRight z 7 else Nat.add (Nat.mul 3 (Nat.shiftRight z 2)) a

lemma noBoost {c : Format} {F P : Series} {d p dp f df : ℕ} {k : ℕ → ℤ × ℤ}
    (s : PF.Feasible F P) (hc : safe c = true) (hd : 11 ≤ d) (hh : d ≤ c.top)
    (hk : Accurate d P F k) (hp : reg p dp = PF.encode c.r d P)
    (hf : reg f df = PF.encode c.r d F) (u af ap n : ℕ) :
    boostTest (c.r+1) u c.maxBits d p dp f df af ap k n = false := by
  obtain ⟨ha,_,_,fit⟩ := guard_ok hc hh
  unfold boostTest
  exact finish_test (h := mPlan (makePlan (c.r+1) d k)) s fit hd (hh.trans ha) hk hp hf
    rfl rfl rfl rfl rfl rfl

def weight (d : Nat) := Nat.land (Nat.shiftRight 0x20020001001998de878c55f30e94ad64a58420e956063239563896547c841749e9158ab45953c9172dcfca355d71f18cf24bd5391a78f828ef4542351c486e460a212d04e8a02801fc539c88040e20b0a2e5535b31d0097697f6322fd5aa8ab434323e55325591921c54f468f44402d21a4ea9c2991d64d48b1c5eaab85404a905cdae09c0c88643aa439dacbd94ef3f86000fad8003ec60010008004002001000 (Nat.mul 13 d)) 8191
def cutH (d : Nat) := Nat.land (Nat.shiftRight 0x8004002000c008003de9f04d5f729b8f5f1aee36dc3629df0da16ebb621d28dbf69bb995c4ed7b703ba0de8ce4e7523b81e30dfe6abb8b9ca0ed677f3c6deceeb66aabefdcb6f2c78eb815d8cedd7a13d05ec2ea66923f71dacec47693e59e76faf79abe7de38fcc76f3a19e90f6e7d23ea1e8cfd57d53c89dbcf337a5bc35f36f907dbbfa5fa6fc97bfbc7df4efc17e33f86000fad8003ec60010008004002001000 (Nat.mul 13 d)) 8191
def topE (d : Nat) := Nat.land (Nat.shiftRight 0x8004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008003ff20010008003fea000ffe8004002000ff68003f7e0010008003dc6000fe18004002000fcd8003e76000fc88003f86000fad8003ec60010008004002001000 (Nat.mul 13 d)) 8191
def checkExtra (d i : Nat) :=
  let p := prefixP 87 d i
  let f := prefixF 87 d i
  Nat.ble d 38 && !(PF.Extra.screen d p.val.toNat p.slope.toNat f.val.toNat f.slope.toNat)
def eOut (d i v : Nat) :=
  if checkExtra d i then Nat.sub v (Nat.mul (topE d) (Nat.add (Nat.shiftRight v 12) 1)) else 0

def offsetN (d : Nat) :=
  Nat.land (Nat.shiftRight 0x5a4b64aba7787765077665658709697765a9a907056547554354038763038525454363054345434200032202000000000000 (Nat.mul 4 d)) 15

def manyN (r u b d p dp f df : Nat) (s : List (Nat × Nat)) (k : Nat → Int × Int) : Bool :=
  fullN r u b d p dp f df s k (offsetN d) ||
    fullN r u b d p dp f df s k 0 ||
    (which d).any (fun j => verifyCost r d p dp f df (fromUnit k r j))


theorem outcomeN {c : Format} {F P : Series} {d p dp f df : ℕ} {k : ℕ → ℤ × ℤ}
    (s : PF.Feasible F P) (hc : safe c = true) (hd : 11 ≤ d) (hh : d ≤ c.top)
    (hk : Accurate d P F k) (hp : reg p dp = PF.encode c.r d P)
    (hf : reg f df = PF.encode c.r d F) (u : ℕ) (ls : List (ℕ × ℕ)) :
    cheapTest (c.r+1) d p dp f df = false ∧
    manyN (c.r+1) u c.maxBits d p dp f df ls k = false := by
  obtain ⟨ha,hb,hc1,hc2⟩ := guard_ok hc hh
  have hu := hh.trans ha
  have hi := indices hd hu
  have no (x : Lump) (ht : PF.isQuad c.r d (last d) P F c.limit (quad x)) :
      verifyCost (c.r+1) d p dp f df x = false := by
    apply Bool.eq_false_iff.mpr
    intro hx
    have he := verify_cost hd hu hx
    rw [hp,hf,PF.no_quad s hc2 (by unfold last; omega) ht] at he
    contradiction
  have noSingle (j : ℕ) (hj : good d j = true) :
      verifyCost (c.r+1) d p dp f df (fromUnit k (c.r+1) j) = false := by
    have h := row_ok hk hj c.r 1
    apply no
    rw [single k c.r j h.2.1]
    apply h.2.2.up
    rw [abs_one,Format.limit]
    have : 1 ≤ (2:ℤ)^c.maxBits := one_le_pow₀ (by decide)
    omega
  have noFull (ss : ℕ) : fullN (c.r+1) u c.maxBits d p dp f df ls k ss = false := by
    unfold fullN
    exact finish_test (h := mPlan (makePlan (c.r+1) d k)) s hc2 hd hu hk hp hf rfl rfl rfl rfl rfl rfl
  refine ⟨?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hx
    have he := direct_reject hd hu hx
    rw [hp,hf,PF.no_direct s hc1] at he
    contradiction
  · rw [manyN,noFull,noFull,Bool.false_or,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro htest
    obtain ⟨j,hj,he⟩ := List.any_eq_true.mp htest
    rw [noSingle j (hi.2.1 j hj)] at he
    contradiction

def selectOK (d j : ℕ) :=
  decide (d ≤ j ∧ j < 220 ∧ j ≤ d+11) && Slim.isPrim j

def safeN (c : Format) : Bool :=
  safe c && (List.range (c.top+1)).all (fun d => decide (d < 11) ||
    (PF.fitsB c.r d (quick d) 1 && PF.fitsB c.r d (q2 d) 1))

lemma select_ok {d : ℕ} (hd : 11 ≤ d) (hu : d ≤ 99) :
    selectOK d (quick d) = true ∧
    (Nat.ble (Nat.sub (q2 d) d) 11 = true → selectOK d (q2 d) = true) := by
  have tab : (List.range 100).all (fun i => decide (i < 11) ||
      (selectOK i (quick i) && (!Nat.ble (Nat.sub (q2 i) i) 11 || selectOK i (q2 i)))) = true := by
    decide +kernel
  have hh := List.all_eq_true.mp tab d (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hh
  obtain ⟨ha,hb⟩ := hh.resolve_left (by omega)
  exact ⟨ha,fun h => hb.resolve_left (by rw [h]; decide)⟩

lemma early_out {c : Format} {F P : Series} {n d x y p dp f df : ℕ}
    (s : PF.Feasible F P) (hc : safeN c = true) (hn : 11 ≤ n) (hd : n ≤ d) (hh : d ≤ c.top)
    (hx : (x:ℤ) = (PF.encode c.r n F).val) (hy : (y:ℤ) = (PF.encode c.r n P).val)
    (hp : reg p dp = PF.encode c.r d P) (hf : reg f df = PF.encode c.r d F) :
    singleCheck (lower (c.r+1) n x y) (c.r+1) d p dp f df (quick d) = false ∧
    (Nat.ble (Nat.sub (q2 d) d) 11 &&
      singleCheck (lower (c.r+1) n x y) (c.r+1) d p dp f df (q2 d)) = false := by
  rw [safeN,Bool.and_eq_true] at hc
  obtain ⟨hs,ht⟩ := hc
  have h := List.all_eq_true.mp ht d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := h.resolve_left (by omega)
  have hu := hh.trans (guard_ok hs hh).1
  obtain ⟨ha,hb⟩ := select_ok (hn.trans hd) hu
  have valid (j : ℕ) (fit : PF.fitsB c.r d j 1 = true) (hj : selectOK d j = true) :
      singleCheck (lower (c.r+1) n x y) (c.r+1) d p dp f df j = false := by
    simp only [selectOK,Bool.and_eq_true,decide_eq_true_eq] at hj
    exact single_ok s (PF.fits_of_true fit) hd hj.1.1 (by omega) hj.1.2.1
      ((PF.rad_ok _).symm.trans (Slim.radius_zero hj.2)) hx hy hp hf
  refine ⟨valid _ he.1 ha,?_⟩
  by_cases e : Nat.ble (Nat.sub (q2 d) d) 11 = true
  · rw [valid _ he.2 (hb e),Bool.and_false]
  rw [Bool.eq_false_iff.mpr e,Bool.false_and]

lemma no_extra {F P : Series} {d i : ℕ}
    (s : PF.Feasible F P) (hm : PF.Matches F P d i) (v : ℕ) : eOut d i v = 0 := by
  have he : checkExtra d i = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [checkExtra,Bool.and_eq_true,Nat.ble_eq,Bool.not_eq_true'] at h
    obtain ⟨hp,hf⟩ := hm 87
    rw [preP] at hp
    rw [preF] at hf
    have hp' (j : ℕ) := (s.bp j).trans (show parityBound j ≤ 1 by unfold parityBound; split <;> simp)
    have hb : (d:ℤ)+2 ≤ PF.base 87 := by unfold PF.base; norm_num; omega
    have u := PF.Extra.screen_ok s h.1 (begin_ok s.p0 hp' hb hp) (begin_ok s.f0 s.bf hb hf)
    exact Bool.noConfusion (u.symm.trans h.2)
  simp [eOut,he]

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Replay
noncomputable section
def runN (lowB : Nat → Nat → Nat) (k : Scores) (r u b : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Nat → Nat → Nat
  | 0,_,_,_,_,_,_,_,_,_,_ => 0
  | t+1,d,p,dp,f,df,af,ap,ll,v,idx =>
    let ss := (af,ap)::ll
    if cheapTest r d p dp f df then v
    else if singleCheck lowB r d p dp f df (quick d) then v
    else
      let z := Nat.land v 4095
      let w := weight d
      let hi := topE d
      let y := Nat.shiftRight v 12
      let out := Nat.add (Nat.mul w y) z
      let mid := cutH d
      let finish := Nat.add (Nat.mul (Nat.sub mid w) y) (Nat.sub z w)
      if Nat.ble w z then
        if Nat.ble hi z then eOut d idx v else
        if Nat.ble mid z then
          let rest := Nat.add (Nat.mul (Nat.sub hi mid) y) (Nat.sub z mid)
          if boostTest r u b d p dp f df af ap (k d) (bonusKey rest) then bonusEnd rest else 0
        else
        if Nat.ble (Nat.sub (q2 d) d) 11 && singleCheck lowB r d p dp f df (q2 d) then finish else
        if manyN r u b d p dp f df ss (k d) then finish
        else 0
      else
        let n := d+1
        let a := Nat.shiftLeft p r
        let l := Nat.shiftLeft dp r
        let c := Nat.shiftLeft f r
        let y := Nat.shiftLeft df r
        let ah := Nat.shiftLeft af u
        let ph := Nat.shiftLeft ap u
        let part := fun w m g x j =>
          if beta n = 0 then runN lowB k r u b t n a l w m g ph ss x j
          else
            let q := runN lowB k r u b t n (Nat.add a 1) (Nat.add l (n+1)) w m g (Nat.add ph 1) ss x j
            if q=0 then 0 else runN lowB k r u b t n (Nat.sub a 1) (Nat.sub l (n+1)) w m g (Nat.sub ph 1) ss q (Nat.add j 1)
        let z := part (Nat.add c 1) (Nat.add y (n+1)) (Nat.add ah 1) out (Nat.mul 4 idx)
        if z=0 then 0 else part (Nat.sub c 1) (Nat.sub y (n+1)) (Nat.sub ah 1) z (Nat.add (Nat.mul 4 idx) 2)

def fastN (k : Scores) (c : Format) (u d i v : Nat) :=
  let p := prefixP c.r d i
  let f := prefixF c.r d i
  let af := (prefixF (u-1) d i).val.toNat
  let ap := (prefixP (u-1) d i).val.toNat
  let ll := (List.range 15).map (fun j => (rdiv af (Nat.mul u (j+1)),rdiv ap (Nat.mul u (j+1))))
  runN (lower (c.r+1) d f.val.toNat p.val.toNat) k (c.r+1) u c.maxBits (c.top+1-d) d p.val.toNat p.slope.toNat f.val.toNat f.slope.toNat af ap ll v i



lemma fwdN {r d p dp : ℕ} {A : Series} {z : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hp : reg p dp = PF.encode r d A) (h0 : constantCoeff A = 1) (ha : ∀ i, |coeff i A| ≤ 1)
    (h : coeff (d+1) A = 1 ∨ coeff (d+1) A = -1) (hb : (d:ℤ)+2 ≤ PF.base r)
    (i j : ℕ) (go : ∀ a b g x, reg a b = PF.encode r (d+1) A →
      (coeff (d+1) A = 1 → z a b g x i = 0) ∧
      (coeff (d+1) A = -1 → z a b g x (Nat.add i j) = 0)) (w v : ℕ) :
    (let a := Nat.shiftLeft p (r+1)
     let l := Nat.shiftLeft dp (r+1)
     let q := z (Nat.add a 1) (Nat.add l (d+1+1)) (Nat.add w 1) v i
     if q = 0 then 0 else z (Nat.sub a 1) (Nat.sub l (d+1+1)) (Nat.sub w 1) q (Nat.add i j)) = 0 := by
  dsimp only
  rcases h with h | h
  · rw [(go _ _ _ _ (reg_plus hp h)).1 h,if_pos rfl]
  split
  · rfl
  exact (go _ _ _ _ (reg_minus hp h0 ha hb h)).2 h

set_option maxHeartbeats 1600000 in
lemma walkN {c : Format} {F P : Series} {k : Scores} {n x y : ℕ}
    (s : PF.Feasible F P) (hc : safeN c = true)
    (hk : ∀ d, 11 ≤ d → d ≤ 99 → Accurate d P F (k d))
    (hn : 11 ≤ n) (hx : (x:ℤ) = (PF.encode c.r n F).val) (hy : (y:ℤ) = (PF.encode c.r n P).val)
    (u t d p dp f df af ap : ℕ) (ll : List (ℕ × ℕ)) (v i : ℕ)
    (hd : n ≤ d) (hh : d + t ≤ c.top+1) (hp : reg p dp = PF.encode c.r d P)
    (hf : reg f df = PF.encode c.r d F) (hm : PF.Matches F P d i) :
    runN (lower (c.r+1) n x y) k (c.r+1) u c.maxBits t d p dp f df af ap ll v i = 0 := by
  induction t generalizing d p dp f df af ap ll v i with
  | zero => rfl
  | succ t ih =>
    have hd' : d ≤ c.top := by omega
    have hs : safe c = true := by rw [safeN,Bool.and_eq_true] at hc; exact hc.1
    obtain ⟨hu,_,fit,_⟩ := guard_ok hs hd'
    obtain ⟨he,he'⟩ := outcomeN s hs (hn.trans hd) hd' (hk d (by omega) (by omega)) hp hf u ((af,ap)::ll)
    obtain ⟨hz,hz'⟩ := early_out s hc hn hd hd' hx hy hp hf
    have hnb := noBoost s hs (hn.trans hd) hd' (hk d (by omega) (by omega)) hp hf u af ap
    rw [runN]
    simp only [he,hz,hz',he',hnb,no_extra s hm,Bool.false_eq_true,↓reduceIte,ite_self]
    split
    · rfl
    have hbase : (d:ℤ)+2 ≤ PF.base c.r := by have := fit.hb; omega
    let ss := (af,ap)::ll
    let ph := Nat.shiftLeft ap u
    let a := Nat.shiftLeft p (c.r+1)
    let l := Nat.shiftLeft dp (c.r+1)
    let bot := lower (c.r+1) n x y
    let part (w m g v idx : ℕ) :=
      if beta (d+1) = 0 then runN bot k (c.r+1) u c.maxBits t (d+1) a l w m g ph ss v idx
      else
        let q := runN bot k (c.r+1) u c.maxBits t (d+1) (Nat.add a 1) (Nat.add l (d+1+1)) w m g (Nat.add ph 1) ss v idx
        if q = 0 then 0 else runN bot k (c.r+1) u c.maxBits t (d+1) (Nat.sub a 1) (Nat.sub l (d+1+1)) w m g (Nat.sub ph 1) ss q (Nat.add idx 1)
    have aux (w m g v : ℕ) (hw : reg w m = PF.encode c.r (d+1) F)
        (j : ℕ) (hj : j = 0 ∨ j = 2) (et : coeff (d+1) F = PF.keyF j) :
        part w m g v (4*i+j) = 0 := by
      have hb := betaEq (d+1) (by omega)
      have he := beta_nat (d+1) (by omega)
      have hsign := s.ps (d+1)
      have hjp : PF.keyP (d+1) j = parityBound (d+1) := by
        rw [←hb,he]; rcases hj with rfl|rfl <;> rfl
      unfold part
      split
      · rename_i h
        rw [h] at hb
        have hn0 : coeff (d+1) P = 0 := by omega
        exact ih _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (reg_zero hp hn0) hw
          (PF.extend hm j (by omega) (by omega) et)
      rename_i h
      have h1 : parityBound (d+1) = 1 := by unfold parityBound at *; split at * <;> omega
      rw [h1] at hsign
      have hp' (l : ℕ) := (s.bp l).trans (show parityBound l ≤ 1 by unfold parityBound; split <;> simp)
      apply fwdN (z := fun n b y z v => runN bot k (c.r+1) u c.maxBits t (d+1) n b w m g y ss z v)
        hp s.p0 hp' hsign hbase (4*i+j) 1 _ ph v
      intro n b y z ham
      constructor
      · intro e
        exact ih _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) ham hw (PF.extend hm j (by omega) (by omega) et)
      intro e
      have hm' : PF.Matches F P (d+1) (4*i+(j+1)) := by
        apply PF.extend hm (j+1) (by omega)
        · have hw : PF.keyP (d+1) (j+1) = -parityBound (d+1) := by
            rw [←hb,he]; rcases hj with rfl|rfl <;> rfl
          omega
        · rcases hj with rfl|rfl <;> exact et
      rw [aN,Nat.add_assoc]
      exact ih _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) ham hw hm'
    apply fwdN (z := part) hf s.f0 s.bf (s.fs (d+1)) hbase (Nat.mul 4 i) 2 _
      (Nat.shiftLeft af u) (Nat.add (Nat.mul (weight d) (Nat.shiftRight v 12)) (Nat.land v 4095))
    intro w m g x hw
    exact ⟨aux w m g x hw 0 (Or.inl rfl),aux w m g x hw 2 (Or.inr rfl)⟩

theorem fastN_zero {c : Format} {F P : Series} {d i : ℕ} {k : Scores}
    (s : PF.Feasible F P) (hc : safeN c = true) (hm : PF.Matches F P d i)
    (hk : ∀ j, 11 ≤ j → j ≤ 99 → Accurate j P F (k j))
    (hd : 11 ≤ d) (u v : ℕ) : fastN k c u d i v = 0 := by
  unfold fastN
  by_cases ht : d ≤ c.top
  · have hs : safe c = true := by rw [safeN,Bool.and_eq_true] at hc; exact hc.1
    have hb := (guard_ok hs ht).2.2.1.hb
    obtain ⟨hp,hf⟩ := hm c.r
    rw [preP] at hp
    rw [preF] at hf
    have hp' (j : ℕ) := (s.bp j).trans (show parityBound j ≤ 1 by unfold parityBound; split <;> simp)
    have ep := begin_ok s.p0 hp' (by omega) hp
    have ef := begin_ok s.f0 s.bf (by omega) hf
    exact walkN s hc hk hd (congrArg PF.Prefix.val ef) (congrArg PF.Prefix.val ep)
      _ _ _ _ _ _ _ _ _ _ _ _ le_rfl (by omega) ep ef hm
  rw [Nat.sub_eq_zero_of_le (by omega : c.top+1 ≤ d)]
  rfl

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset PF
noncomputable section

lemma pop {A : Series} {d : ℕ} {q : ℤ} {z : ℕ → PF.Prefix}
    (ha : ∀ t, |coeff t A| ≤ 1) (hq : |q| ≤ 1)
    (he : ∀ r, encode r (d+1) A = push r (d+1) (z r) q) :
    ∀ r, encode r d A = z r := by
  have h := congrArg PF.Prefix.val (he 1)
  rw [encode_step] at h
  simp only [push,PF.base] at h
  have h1 := abs_le.mp (ha (d+1))
  have h2 := abs_le.mp hq
  have eq : coeff (d+1) A = q := by norm_num at h; omega
  intro r
  have hr := he r
  rw [encode_step,eq,push,push,PF.Prefix.mk.injEq,add_left_inj,add_left_inj] at hr
  have nz : PF.base r ≠ 0 := by unfold PF.base; positivity
  have e1 := mul_right_cancel₀ nz hr.1
  have e2 := mul_right_cancel₀ nz hr.2
  exact congrArg₂ PF.Prefix.mk e1 e2

lemma back_one {F P : Series} {n x : ℕ} (s : Feasible F P)
    (h : Matches F P (n+1) x) : Matches F P n (x/4) := by
  have eF : |keyF (x%4)| ≤ 1 := by unfold keyF; split <;> simp
  have eP : |keyP (n+1) (x%4)| ≤ 1 := by
    rcases beta_le (n+1) with e|e <;> unfold keyP <;> split <;> simp [e]
  have bp (j : ℕ) := (s.bp j).trans (show parityBound j ≤ 1 by unfold parityBound; split <;> simp)
  intro r
  exact ⟨pop (z := fun t => prefixP t n (x/4)) bp eP (fun t => by rw [(h t).1,prefixP]) r,
    pop (z := fun t => prefixF t n (x/4)) s.bf eF (fun t => by rw [(h t).2,prefixF]) r⟩

lemma initial {F P : Series} {n x : ℕ} (s : Feasible F P)
    (h : Matches F P n x) (hn : 9 ≤ n) :
    Matches F P 9 (Nat.shiftRight x (Nat.mul 2 (Nat.sub n 9))) := by
  rw [shiftRight_eq,mN,pow_mul]
  change Matches F P 9 (x/4^(n-9))
  induction n,hn using Nat.le_induction generalizing x with
  | base => simpa using h
  | succ m hm ih =>
    rw [Nat.succ_sub hm,pow_succ',←Nat.div_div_eq_div_mul]
    exact ih (back_one s h)

def move (z : Int × Int) (v : Int) := (z.1 * 4 + v,z.2 * 2^30 + v)

def states (g : Nat → Int) : Nat → List (Int × Int)
  | 0 => [(1,1)]
  | d+1 =>
    let y := g (d+1)
    (states g d).flatMap fun z =>
      if y = 0 then [move z y] else [move z y,move z (-y)]

lemma digits_present {A : Series} {g : ℕ → ℤ} (ha : constantCoeff A = 1)
    (hs : ∀ i ≤ 9, coeff i A = g i ∨ coeff i A = -g i) (n : ℕ) (hn : n ≤ 9) :
    ((encode 1 n A).val,(encode 29 n A).val) ∈ states g n := by
  induction n with
  | zero => simp [encode_zero ha,states,start]
  | succ n ih =>
    rw [states,List.mem_flatMap,encode_step,encode_step]
    refine ⟨_,ih (by omega),?_⟩
    change move ((encode 1 n A).val,(encode 29 n A).val) (coeff (n+1) A) ∈ (_ : List (ℤ × ℤ))
    rcases hs (n+1) hn with e|e <;> rw [e] <;> split
    · simp
    · simp
    · rename_i hz
      simp [hz]
    simp

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset PF
noncomputable section

def convolution (f g : ℕ → ℤ) (t : ℕ) :=
  ∑ i ∈ range (t+1), f i * g (t-i)

lemma word_conv (B : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    word B n f * word B n g ≡ word B n (convolution f g) [ZMOD B^n] := by
  have h := sum_Ico_Ico_comm 0 n (fun i j => f i * g (j-i) * B^j)
  simp only [Nat.Ico_zero_eq_range] at h
  apply Int.ModEq.symm
  simp only [word,convolution,sum_mul,←h]
  rw [Int.modEq_iff_dvd,←sum_sub_distrib]
  apply dvd_sum
  intro i hi
  rw [mul_sum,sum_Ico_eq_sum_range]
  rw [←sum_range_add_sum_Ico (fun j => f i * B^i * (g j * B^j)) (Nat.sub_le n i)]
  have e : ∑ j ∈ range (n-i), f i * B^i * (g j * B^j) =
      ∑ j ∈ range (n-i), f i * g (i+j-i) * B^(i+j) := by
    apply sum_congr rfl
    intro j hj
    rw [Nat.add_sub_cancel_left,pow_add]
    ring
  rw [e,add_sub_cancel_left]
  apply dvd_sum
  intro j hj
  have hu := (mem_Ico.mp hj).1
  rw [show f i * B^i * (g j * B^j) = f i*g j*B^(i+j) by rw [pow_add];ring]
  exact dvd_mul_of_dvd_right (pow_dvd_pow B (by omega)) _

lemma read_base {n B i : ℕ} {f : ℕ → ℕ} (hb : 0 < B)
    (hs : ∀ t < n, f t < B) (hi : i < n) :
    nword B n f / B^i % B = f i := by
  have e := read_at hb hs hi
  rw [add_comm (B^n),show B^n = B^i*(B*B^(n-i-1)) by rw [←pow_succ',←pow_add];congr 1; omega,
    Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left] at e
  exact e

lemma getDigit {n r i a : ℕ} {f : ℕ → ℤ}
    (h : (a:ℤ) ≡ word (PF.base r) n f [ZMOD PF.base r^n])
    (hs : ∀ j < n, 0 ≤ f j ∧ f j < PF.base r) (hi : i < n) :
    (Nat.land (Nat.shiftRight a (Nat.mul i (r+1))) (low (r+1)):ℤ) = f i := by
  let B : ℕ := 2^(r+1)
  have hb : 0 < B := by unfold B; positivity
  have he : (B:ℤ) = PF.base r := by simp [B,PF.base]
  let g (j : ℕ) := (f j).toNat
  have hg (j : ℕ) (hj : j < n) : g j < B := by
    rw [show g j = (f j).toNat by rfl,Int.toNat_lt' hb,he]
    exact (hs j hj).2
  rw [←he,word_cast (fun i hi => (hs i hi).1),← Nat.cast_pow] at h
  have e : a % B^n = nword B n g := by
    have hc : (a:ℤ) % (↑(B^n:ℕ):ℤ) = (nword B n g:ℤ) % (↑(B^n:ℕ):ℤ) := h
    rw [←Int.natCast_mod,←Int.natCast_mod,Nat.mod_eq_of_lt (nw_lim hb hg)] at hc
    exact Int.ofNat_inj.mp hc
  have hc := read_base hb hg hi
  rw [←e] at hc
  have hh : a % B^n / B^i % B = a / B^i % B := by
    have eq : B^n * (a/B^n) = B^i * (B*(B^(n-i-1)*(a/B^n))) := by
      rw [←mul_assoc B,←pow_succ',←mul_assoc,←pow_add,show i+(n-i-1+1)=n by omega]
    conv_rhs => rw [←Nat.mod_add_div a (B^n)]
    rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]
  rw [hh] at hc
  rw [masked,shiftRight_eq,mN,mul_comm i,pow_mul]
  rw [show 2^(r+1) = B by rfl,hc]
  exact Int.toNat_of_nonneg (hs i hi).1

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open Replay
noncomputable section

def beta0 (d : Nat) :=
  Nat.land (Nat.shiftRight 0x1000000000000000000000000000000000000000000000000000000000000000000000000001000000040000000000000040000000000000040000000000000000000000000000000000001000000000000001000000040000000000000000000000000000040000000000000000000000000000040000001000000040000000000000040000001000000000000001000000040000001000000040000001000000040000001000000000000001000000000000000000000040000000000000040000001000000040000001000000000000000000000000000000000000000000001000000000000001000000000000000000000040000000000000040000000000000000000000000000040000001000000000000001000000040000000000000000000000000000000000000000000000000000000000000000001000000040000000000000000000000000000040000000000000000000000000000040000001000000040000000000000040000000000000000000000000000040000000000000000000001000000040000001000000000000001000000000000001000000000000000000000040000001000000040000001000000040000000000000040000001 (Nat.mul (Nat.add d 1) 30)) (low 300)

def dense (x : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i a =>
    let b := Nat.mul 30 i
    Nat.add a (Nat.shiftLeft (Nat.land x (unit b)) b)) 5

def reverseTen (x : Nat) :=
  let y := swapLanes 30 16 4 (Nat.land (Nat.add x (pad 30 10)) (low 300))
  Nat.sub (Nat.shiftRight (Nat.add y (unit 480)) 180) (pad 30 10)

def smallMagn (v : Nat) :=
  let x := Nat.add v (pad 30 10)
  let g := Nat.land x (pad 30 10)
  let p := Nat.sub (Nat.land x (Nat.mul (Nat.shiftRight g 29) (low 30))) g
  Nat.sub (Nat.add (Nat.mul p 2) (unit 300)) v

def denseSquare (x : Int) :=
  let y := x.toNat
  let v := reverseTen (round (unit 810) (Nat.mul y y))
  (v,Nat.land (smallMagn v) (low 300))

def dataP (d : Nat) :=
  let y := beta0 d
  let b := dense y
  (b,Nat.sub (Nat.mul y y) b)

def dataF : Nat × Nat :=
  (0x1000000000000001000000000000001000000000000001000000000000001,
   0x280000008000000200000006000000180000004000000100000002000000080000000)

def component (s a : Nat × Nat) (t : Nat) : Int × Int :=
  let u := Nat.mul t 30
  let x := Nat.add (Nat.mul s.1 a.1) (pad 30 10)
  let y := Nat.mul s.2 a.2
  ((Nat.land (Nat.shiftRight x u) (low 30):Int)-(half 30:Nat),
    Nat.land (Nat.shiftRight y u) (low 30))

def seedN (n x : Nat) : Scores :=
  let v := Nat.shiftRight x (Nat.mul 2 (Nat.sub n 9))
  let p := denseSquare (prefixP 29 9 v).val
  let f := denseSquare (prefixF 29 9 v).val
  fun d i =>
    let a := Nat.add (Nat.add d d) 2
    if Nat.ble a i then
      let t := Nat.sub i a
      let b := component p (dataP d) t
      let c := component f dataF t
      (b.1-c.1,b.2+c.2)
    else (0,0)

def word10 (g : Nat → Int) := accum (fun i => g i * (2^30)^i) 10

def stores (s : Nat × Nat) (u v : Nat → Int) :=
  ((s.1:Int) % (2^30)^10 == word10 u % (2^30)^10) && ((s.2:Int) % (2^30)^10 == word10 v % (2^30)^10)

def sqcheck (z : Int × Int) :=
  let f := sqr 9 z.1
  stores (denseSquare z.2) f (fun i => (f i).natAbs)

def suppP (j : ℕ) := (Replay.beta j:ℤ)
def suppF (_ : ℕ) := (1:ℤ)
def shape (g : ℕ → ℤ) (d : ℕ) (a : ℕ × ℕ) := stores a (ctr g d) (off g d)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 9000 in
theorem sqF : (states suppF 9).all sqcheck = true := by decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem sqP : (states suppP 9).all sqcheck = true := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem shapes : (List.range 100).all (fun d => shape suppP d (dataP d)) = true := by decide +kernel

theorem shapeF : shape suppF 0 dataF = true := by decide +kernel

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Finset
noncomputable section

def holds (x : ℕ) (f : ℕ → ℤ) :=
  (x:ℤ) ≡ PF.word (PF.base 29) 10 f [ZMOD (PF.base 29)^10]

lemma stores_ok {s : ℕ × ℕ} {u v : ℕ → ℤ} (h : stores s u v = true) :
    holds s.1 u ∧ holds s.2 v := by
  simp only [stores,Bool.and_eq_true,beq_iff_eq,word10,sequence_sum] at h
  exact h

lemma by_square {v : ℤ × ℤ} (h : sqcheck v = true) :
    holds (denseSquare v.2).1 (sqr 9 v.1) ∧
    holds (denseSquare v.2).2 (fun i => |sqr 9 v.1 i|) := by
  have e := stores_ok (s := denseSquare v.2) (u := sqr 9 v.1)
    (v := fun i => (sqr 9 v.1 i).natAbs) h
  simpa only [Int.natCast_natAbs] using e

lemma multiplied {x y : ℕ} {f g : ℕ → ℤ} (hx : holds x f) (hy : holds y g) :
    holds (Nat.mul y x) (convolution f g) := by
  rw [holds,mN,Nat.cast_mul,mul_comm]
  exact (Int.ModEq.mul hx hy).trans (word_conv ..)

lemma plus_pad {x : ℕ} {f : ℕ → ℤ} (hx : holds x f) :
    holds (Nat.add x (pad 30 10)) (fun i => f i + 2^29) := by
  have he : (pad 30 10:ℤ) =
      PF.word (PF.base 29) 10 (fun _ => 2^29) := by
    rw [show 30 = (29:ℕ)+1 by rfl,heads_pad,PF.heads,PF.cast_nword]
    simp [PF.base]
  rw [holds,aN,Nat.cast_add,he]
  have hu : PF.word (PF.base 29) 10 (fun i => f i + 2^29) =
      PF.word (PF.base 29) 10 f + PF.word (PF.base 29) 10 (fun _ => 2^29) := by
    simp only [PF.word,add_mul,sum_add_distrib]
  rw [hu]
  exact Int.ModEq.add hx (Int.ModEq.refl _)

lemma off_bounds (d i : ℕ) (g : ℕ → ℤ) (hb : ∀ j, g j = 0 ∨ g j = 1) :
    0 ≤ off g d i ∧ off g d i ≤ (i+1:ℤ) := by
  rw [off,accum_eq]
  have h (t : ℕ) : 0 ≤ (if t=i-t then 0 else g (d+1+t)*g (d+1+(i-t))) ∧
      (if t=i-t then 0 else g (d+1+t)*g (d+1+(i-t))) ≤ 1 := by
    rcases hb (d+1+t) with a|a <;> rcases hb (d+1+(i-t)) with b|b <;> simp [a,b]
    split <;> simp
  constructor
  · exact sum_nonneg (fun j _ => (h j).1)
  apply le_trans (b := ∑ _j ∈ range (i+1), (1:ℤ))
  · exact sum_le_sum (fun j _ => (h j).2)
  simp

lemma component_ok {s a : ℕ × ℕ} {g f : ℕ → ℤ} {t d : ℕ}
    (hs : holds s.1 f ∧ holds s.2 (fun i => |f i|))
    (ha : shape g d a = true) (hg : ∀ i, g i = 0 ∨ g i = 1)
    (hf : ∀ i ≤ 9, |f i| ≤ 5120) (ht : t ≤ 9) :
    component s a t = (bias f g d t,spanErr f g d t) := by
  have h := stores_ok (s := a) (u := ctr g d) (v := off g d) ha
  have l (i : ℕ) (hi : i < 10) :
      |convolution (ctr g d) f i| ≤ 51200 := by
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b := ∑ _ ∈ range (i+1), (5120:ℤ))
    · apply sum_le_sum
      intro j hj
      have he := hf (i-j) (by omega)
      simp only [ctr]
      split
      · rcases hg (d+1+j/2) with e|e <;> simp [e,he]
      simp
    simp
    omega
  have r (i : ℕ) (hi : i < 10) :
      0 ≤ convolution (off g d) (fun j => |f j|) i ∧
        convolution (off g d) (fun j => |f j|) i < PF.base 29 := by
    constructor
    · exact sum_nonneg fun j _ => mul_nonneg (off_bounds d j g hg).1 (abs_nonneg _)
    apply lt_of_le_of_lt (b := ∑ _ ∈ range (i+1), (51200:ℤ))
    · apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      have hu := (off_bounds d j g hg).2
      exact mul_le_mul (by omega : off g d j ≤ 10) (hf (i-j) (by omega)) (abs_nonneg _) (by decide)
    simp [PF.base]
    omega
  have u := getDigit (r := 29) (n := 10) (i := t)
    (plus_pad (multiplied h.1 hs.1)) (fun i hi => by
      have := abs_le.mp (l i hi)
      unfold PF.base
      omega) (by omega)
  have v := getDigit (r := 29) (n := 10) (i := t) (multiplied h.2 hs.2) r (by omega)
  have z : (half 30:ℤ) = 2^29 := half_eq 29
  unfold component
  dsimp only
  rw [u,v,z,add_sub_cancel_right,bias,spanErr,accum_eq,accum_eq]
  simp only [convolution,Int.natCast_natAbs]

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open PowerSeries Replay
noncomputable section

lemma sq_ok {A : Series} {k : ℕ → ℤ} (ha : constantCoeff A = 1)
    (hg : ∀ i ≤ 9, coeff i A = k i ∨ coeff i A = -k i)
    (hu : ∀ i, |coeff i A| ≤ 1) (hb : ∀ i, k i = 0 ∨ k i = 1)
    (ht : (states k 9).all sqcheck = true)
    {a : ℕ × ℕ} {d t : ℕ} (hd : shape k d a = true) (h : t ≤ 9) :
    component (denseSquare (PF.encode 29 9 A).val) a t =
      (bias (sqr 9 (PF.encode 1 9 A).val) k d t,spanErr (sqr 9 (PF.encode 1 9 A).val) k d t) := by
  have hs := by_square (List.all_eq_true.mp ht _ (digits_present ha hg 9 le_rfl))
  have he (i : ℕ) (hi : i ≤ 9) : |sqr 9 (PF.encode 1 9 A).val i| ≤ 5120 := by
    rw [sqr_ok ha hu le_rfl (le_refl 9) hi]
    exact inc_bound ha hu hi
  exact component_ok hs hd hb he h

lemma seed_ok {F P : Series} {n x d : ℕ} (s : PF.Feasible F P) (m : PF.Matches F P n x)
    (hn : 9 ≤ n) (hd : 11 ≤ d) (hh : d ≤ 99) : Accurate d P F (seedN n x d) := by
  let v := Nat.shiftRight x (Nat.mul 2 (Nat.sub n 9))
  have h : PF.Matches F P 9 v := initial s m hn
  have pe (r : ℕ) : (prefixP r 9 v).val = (PF.encode r 9 P).val := by
    rw [(h r).1,preP]
    rfl
  have fe (r : ℕ) : (prefixF r 9 v).val = (PF.encode r 9 F).val := by
    rw [(h r).2,preF]
    rfl
  have ps (i : ℕ) (hi : i ≤ 9) : coeff i P = suppP i ∨ coeff i P = -suppP i := by
    unfold suppP
    change coeff i P = (PF.beta i:ℤ) ∨ coeff i P = -(PF.beta i:ℤ)
    rw [PF.beta_eq (by omega : i < 220)]
    exact s.ps i
  have hp (j : ℕ) := (s.bp j).trans (show parityBound j ≤ 1 by unfold parityBound; split <;> simp)
  have ht (i : ℕ) : suppP i = 0 ∨ suppP i = 1 := by
    change (PF.beta i:ℤ) = 0 ∨ (PF.beta i:ℤ) = 1
    rcases PF.beta_le i with he|he <;> simp [he]
  have hP := List.all_eq_true.mp shapes d (List.mem_range.mpr (by omega))
  have hF : shape suppF d dataF = true := by
    have h1 : ctr suppF d = ctr suppF 0 := rfl
    have h2 : off suppF d = off suppF 0 := rfl
    rw [shape,h1,h2]
    exact shapeF
  intro i hi
  rw [← scores_ok s h le_rfl (by omega) hh i hi]
  simp only [seedN,scores,total,Nat.ble_eq,aN]
  rw [show d+d+2 = 2*(d+1) by omega]
  split
  · rename_i he
    unfold last at hi
    have hq : i-2*(d+1) ≤ 9 := by omega
    have hu := sq_ok s.p0 ps hp ht sqP hP hq
    have hv := sq_ok s.f0 (fun j _ => s.fs j) s.bf (fun _ => Or.inr rfl) sqF hF hq
    rw [show Nat.sub i (2*(d+1)) = i-2*(d+1) from rfl,pe 29,fe 29,pe 1,fe 1,hu,hv]
    rfl
  rfl

theorem marked {c : Format} {d i : ℕ} (hc : safeN c = true) (hd : 11 ≤ d) (u v : ℕ)
    (hr : fastN (seedN d i) c u d i v ≠ 0) : PF.Block d i := by
  intro F P s m
  exact hr (fastN_zero s hc m (fun j h h' => seed_ok s m (by omega) h h') hd u v)

def aboveN (c : Format) (u : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,d,i,v => fastN (seedN d i) c u d i v
  | n+1,d,i,v =>
    if Replay.direct c.r d (prefixP c.r d i) (prefixF c.r d i) then v
    else
      if Nat.ble (topE d) (Nat.land v 4095) then eOut d i v else
      let y := aboveN c u n (d+1)
      let casesP (j : Nat) := if beta (d+1) = 1 then joinP (y j) (y (j+1)) else y j
      joinP (casesP (4*i)) (casesP (4*i+2)) (Nat.add (Nat.mul (weight d) (Nat.shiftRight v 12)) (Nat.land v 4095))

theorem aboveN_ok {c : Format} {u n d i v : ℕ} (hc : safeN c = true)
    (ht : 11 ≤ c.top) (hk : 11-d = n)
    (h : aboveN c u n d i v ≠ 0) : PF.Block d i := by
  induction n generalizing d i v with
  | zero => exact marked hc (by omega) u v h
  | succ n ih =>
    have hs : safe c = true := by rw [safeN,Bool.and_eq_true] at hc; exact hc.1
    rw [aboveN] at h
    split at h
    · rename_i e
      intro F P s m
      rw [Replay.direct_eq,←preP,←preF,←(m c.r).1,←(m c.r).2,
        PF.no_direct s (guard_ok hs (by omega : d ≤ c.top)).2.2.1] at e
      contradiction
    split at h
    · intro F P s m
      exact h (no_extra s m v)
    have h1 := joinP_ok h
    have h2 := calc_ok (by omega : d+1 < 220) h1.1
    have h3 := calc_ok (by omega : d+1 < 220) h1.2
    exact PF.splitBlock (by omega) (ih (by omega) h2.1) (fun e => ih (by omega) (h2.2 e))
      (fun _ => ih (by omega) h3.1) (fun _ e => ih (by omega) (h3.2 e))

end
end PartitionNine.Jet.Harbor


namespace PartitionNine.Jet.Harbor
open Replay
noncomputable section
abbrev B := PF.Block

theorem u {d v : ℕ}
    (p : B (d+1) (4*v)) (u : B (d+1) (4*v+2)) (h : d < 219 ∧ PF.beta (d+1) ≠ 1 := by decide +kernel) : B d v :=
  PF.splitBlock h.1 p (fun e => (h.2 e).elim) (fun _ => u) (fun _ e => (h.2 e).elim)

theorem q {d v : ℕ}
    (p : B (d+1) (4*v)) (q : B (d+1) (4*v+1)) (u : B (d+1) (4*v+2))
    (y : B (d+1) (4*v+3)) (h : d < 219 := by decide +kernel) : B d v :=
  PF.splitBlock h p (fun _ => q) (fun _ => u) (fun _ _ => y)

theorem root (p : B 1 0) (q : B 1 1) : B 0 0 :=
  PF.splitBlock (by decide) p (fun _ => q) (fun e => (e rfl).elim) (fun e _ => (e rfl).elim)

end
end PartitionNine.Jet.Harbor

namespace PartitionNine.Jet.Harbor
open Replay
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem A {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨146,12,65⟩ 86 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨146,12,65⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem C {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨162,20,65⟩ 86 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨162,20,65⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem D {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨170,24,65⟩ 86 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨170,24,65⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem E {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨178,28,65⟩ 86 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨178,28,65⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem F {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨186,32,65⟩ 86 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨186,32,65⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem G {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨194,36,65⟩ 86 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨194,36,65⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem H {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨203,40,65⟩ 102 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨203,40,65⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem I {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨219,44,72⟩ 102 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨219,44,72⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem J {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨235,48,72⟩ 102 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨235,48,72⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem K {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨251,52,72⟩ 114 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨251,52,72⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem L {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨267,56,82⟩ 114 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨267,56,82⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem M {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨283,60,82⟩ 144 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨283,60,82⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem N {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨299,64,82⟩ 144 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨299,64,82⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem O {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨315,68,82⟩ 144 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨315,68,82⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem P {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨331,72,88⟩ 154 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨331,72,88⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem R {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨347,76,88⟩ 154 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨347,76,88⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem S {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨363,80,88⟩ 154 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨363,80,88⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem T {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨379,84,98⟩ 186 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨379,84,98⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem U {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨395,88,98⟩ 186 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨395,88,98⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem V {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨411,92,98⟩ 186 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨411,92,98⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem W {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨427,96,98⟩ 186 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨427,96,98⟩ = true) (by decide) rfl e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem Y {d i : ℕ} (z : ℕ := 128)
    (e : aboveN ⟨439,99,98⟩ 186 (11-d) d i z ≠ 0 := by decide +kernel) : B d i :=
  aboveN_ok (by decide +kernel : safeN ⟨439,99,98⟩ = true) (by decide) rfl e
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T0 : B 8 4 :=
  (u (q A (u (q (F 0x5d4585bdba54968ba3aa9be7d22a7ba4135bf2e1be458d546c35182c3acf7fe3e90c334f456e10d997b1a55eac6f82e7d2aea77aaa1df4deee0872330245e99146eb2c9a6efe5f61d) (G 0x6f5eda6ead45d3b99bae0a936e861a6fd82f4fb08be6c03797fd8f17b493ba446333c5fcb8dcaa67f3b0524d2da1754c2bbc6e92a0c7459e8053368ed6634da23be6447341099575f0a38488d9bdf90d86b359eab2ffe285507d1566637f1f89cd17183a4e5ebe8a47e1e80759eb44910b747b6e73a03853b03608ad4dcad03d752a70961d250e229ebcba8e9ad39dd2ce4c46d5e461e9b4b930abae011d52ef55d00b047b5404d6f098a291c4da814607b3e9d41d80c00c620c290b57b6bcb6bd450455ca14340bc54fb767ce130bbb4a4d927d97820557ec5c2302bdc55a70a379948e6b4edd7cd7f53f6610441095551336788f4a4198bffdd85d7f8ed00684a18e54cf43962f9763f1a3d32c167f86c6f658b510385d01734563f4441d0b790e46c43c3333625be83a470b3632b53ba6fb753ea2dc380e11e6d43a763cf17fe669a05ed928644e634e3e450ab323fcee665e88ebde0c236287d1ddc28ce3f9d6e71d) A (F 0x19a5d6e4a66483f76a964cca1988d36334f7a7f00d31fe5a003624d4031f9c9e59c3a5da1a2e31940dabf4289160c647b1b5739fcd3ede7ba50ab6845cd6f1d49ae8d779ddb46139440f20c39e9dfe959331e0e8bb21c9669f066b60f7308cd5dabcbaf1ab6501b1f0fc4dd8a0ae7db95ea8c438439c0214a46b9b520342f716d0c2a7cfceee4f6b9491aa30a54dfbfbb9b73ce92052f8b0a3f72c21561f0fd0459960ac2950e08f1e3d8cc5ba2b3e33010de5eaea7bbcadbe86d6f04939e0d2352ba98a8d14b87491331e1c832412bb5279865cc7eb917605e50ca2c86e6e89b97bd9e032e7db536a1b0424c47a045c)) A) A (u A (q (G 0x77e930b47ff37d340f37f367b139686b3a17f9c65eb65264164838d35c0518554f960b93e6aa6915a816e881475fbb9af) (F 0x160334d7e29e477a36b002b98993835e84d33de1f66c2c46a962a1a3a24822589f8cc96be8619df6c46add1d7c06818440026c41fa35af356ef0d559ee861780b404c48c343c49793a07068260ef3083b185900b91c0d665864646816a45aa8d89fda599eecfca7680eb65c48efc4a8a6efce4cd13b5da0c872a2fa20c67d72fb72ea775572a1b60ac055ebcfc0be0936adb85576ef9cf975e04b5b0e4026dc1b9eff6f90b7fd46933320c58e333cd26515532dfc47289f444512fc0c443588dfa3208dafa98855960b14cc7fd6ccebab340752ccf076f4efe0554dd3fc673ae0536d0c7bb5) A (G 0x2b2fb88b07e4adb5f6ecf5e12ec99ca6edf913557e8929b0a614f1f0c42e749f5c349d0abb7d28a59bb4e0d8ee83f54c7d123d7dcc22165ebae713d3d0534a10c1bbdbd699e90cd68c434356a743fd8244880a39809a2c48b7cc301f44cfeeecbd6ed7e54923c665eb1e3122dfdb7839db0c05ab9f15d231d0785b61e50ab8b3a5e2f43e28b7f6830a9b1b915ab98df1ec49709985ca76044686b1a7eb7a816d3cdc8a83946d15a2a7463384fd278f3c311782d3279f1b3e3215dc7b6f05d855d1ee8ae01cf6517147fac514318401b97e339ac7419451d49fa26649346f58f46d2d145ef211017b0019ccff428fcbc45fd2fb0f35b85b6bd4026ee70ed0960f47c334ada3503a957ba9e4cb244124)))) (q A (I 0x95c08cabc9ef4d41c0f139cee1383bdc46c3880d409b22df4327cffa3fc7e4cffdce2579e810e422ae0b77d7103211a7a1de277ee3444d51e8180f7c3cdcc1d4b92fec4da54edd1f614bd2cfd1436b336bebbcba973d9e87b3248e13136ba48db1385ccc01ac672b5f1a1f5e4e7b3b7aeec7889c08589c99df37349abeb1622ffaf94bcb10e2038e5f8c0bfd0dc22ce8b8b1f7e) A (u A (q (E 0x1f6430e1697fe312365628a37180) (G 0x1501e5b5193bb91b45a26d67fad28ddc3e77ee1dc1e1060eddaa138f11979062c7699f3d72dc437319964acaefbb2868fb435b85ef0d6fd20838dca1532184709029a6c9f3719e74441a0fa5ca653ffdb773253fc9a2c1022089827495efcab6a01ff1a23f037ec71e2c78013dbee9f49c85eadfa744bb43c4e5905ba80e4857db9a3f0cea6f2f405a7fef0b0f00077fe3dc61e8867a497a391687a66a293abc9e6e14d9e02fcbfe846c17a872e8b966f6492bd64d299bd) A (I 0x5c36b394fa5b917a3796a94d83e2a57f6ff27cd4988b10b92646f07e55f63ba6306c0a8994eef4ffa73d2bc6a628cf712c8496e3d9cc5875de8b99edb6c13732339577aef699a550afd832b85c1f97ecb1eee0fd2e1f6d7163192c89013f52eb97d60a1f8d999675483468429f4de8e7785b1d4e921134ebc19dbf736b8492adff9e24a4fca4cc77ec685fe62ee3ab21265aeadc984fe38609537279466729b4fa2c92f500617f74e2e485461baae7db1fe73faeea828bf3f00770585247f6349f1c1c77ba98134a5ae1a60d34d489e171d9973d957)))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T1 : B 9 26 :=
  (q A (H 0x86186037038303bc809259a36718a4bdd70275acff2bade176e980ac05a60ae64dcb091e085eab5a7961eaf4b8da7a640baae1a52376e192cb1af444bf810e35b63b0958799634a561077e69a41d6e385c34f578e9746c2eee3062bab38eb36d3a4253f178007c3238e66ac1d3a6e4effd4877a4de0e7b520ad60a3694888e413c2dcd81f32f1437190e79b8afe928f2677551b35e91b824b16af34996cdb9607540951ef0c36f0bcbf2930b6d42619d5c2414c149d2c9d16ec052b3906b5a96a4b946444e6a4ec2e87bef90c5c3e116ca288d066) A (u A (q (F 0x36255f72721865002f63bf017663f60613f0ed24878e19a) (u (q (H 0x2010e1655c9f1f9e4a9cb96cb7fb8578f8b73b9847ea70445fac58c48f099656fc8b082a48f6d46769d842470ab8789acdaad7b89dc624cbf4503828dbac8bd49911fa92e57a64e9c1902a82f5978f01c222feabe5f9ccad1603bfb8b0d0269728b206fed1a6e87c5a388862b240112ee5ba557226347fd8c4c94427c3a68c09b55d799f5ddf11511d3b8d23ea47cfa1de09a3b1d6f60c50697969a1d31054b92b0cffaaf55644ff073f539ba7ca0cf6a2eb93a8071acf7e92282530ad1c1b98cd1251ad4a89431cfa2da1bd5731ccd66f56fee8a13baa26f4204654d00944ff6e4db197d7d3) (C 34776) (H 0x2a458f6fc3500af79829bf978e42d2eeb8c7a77e50f2251ab88163e887e63b44284e51b205a5e8834abbdbcb980593d0cfeaaf9dfc3587dd1d448369b817bc8b67b0f814a39d66388d6c34493251b980407b3361fbe8466282d09762c3f918aeb876b156ff31333acabd28a796c838c7018c47d2c4629fce887f8db82fb350289c3be96fb46b69b545b1718e4ef25344007f7699fb0a819513638ba) (C 18106)) C) A (u C (q (H 0x94aa194ae1c82e3e2f700c675c540198bf20eb0f922bdbb3c7e56f3cb8b433f6b5d8953d41a0c6d8b66fa908cd9f4efc67fdda772e0bad1c6646fcf465f83902ad8b1b60160806bd7b41f4000202073ecdf454e16f5505e0fede374302e37f2d031075fc5b529da5ce8ea2c804f06202f29349f3bdb1a253fb703c07e80818be126533604188ac827e5a039138c9e719053a283799de3b08394c9417cbba5e5c76a61d70e7eb9f38c698abd692cd5429cf92b3562accd4a07743297f858e41a97257df5a142320dff347fa5ca796cfffc6b8c46a1699660c94137da56054d3da2b2b30e91287309e9ba80cd6ea04ad4a7554ec43df5b22c750d660) (C 21395) (q (J 0x179e40e8effa8c15d849d5af631a8104b69df4c3bb6ebe558f94ad493710d1df25881ba0bbe0c31d2c6c82aad0062b9f99e45372ad857a8241ec7891ba1b5d1b719d727c11e9f2f176c) (C 8104) (J 0x3bdca3f78c4da4af08c67d7d0a163e2adadff604aee3f790866f628517b0ffe52e43cd4cfd1e73da955c25e7e9a2c2d302def27fcd742d35988a10648c7e58223717f9ec472aaf6384eeb57854ea49d1e8d698790f6ffb4bf667d21173b19a63ade039343) (G 0x230e5295580cc3d8f60e64904454076cd932ee0aabe6d1144f5fd5aed4284d83baa6ef39932c5e6209110732e2f80d7e2bb26c9f84a3ca9ba85a6a6ec0fd611bc83f2bd4cd6753b4176d81517f582f207e4ff0d03792f17aa85ea73e6f3c835a14ae6d02ae2374592359b0177206ccca77c33e4f76b8c456ddcc82b90c35d21d995217753a38d2fc6396be3f92ecb8c28037cd175cd893bc1265a8137d723bf51e3f32ed7cf11cddf6714ae341c500221c9ff32fb13cbf7862662ac244874e5af4bdb9276c71cfad9c8b94caa60e4101976fb0f7bf0b499ba0652be3b966074292b01e53b77f6f728a655700c7084c5)) (C 39131))))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T2 : B 5 0 :=
  (q (q (G 0x2eaa5551358b815cf45a4bfec3072a59c8fdc7007fbbf4f6259e246a1ced61b4569e5fc414c13bbfe5822a5c2544867b214eadc4a8b4cef7b0f86f0082e159aeca8e6fce3743fb8c026f846f249b7e011d978) (u T0 (u (E 0x1cc2dea8617982bf3d7e0a54b254160aad115c462fc499cc8e8ba55a77093e38878d9d0184eb) T1)) A (u (F 0x143aad5ec7bf835d8f30dfd57e78ff85c3faeca222a645eb346c4ea928654a546f0271fb9cf12b228c0f2a32c986eea79e38d) (u (E 0x6b18e037e0b59192f3774) (q A (F 0x7efb676c010e69e2e19e4c5b191d68ebf261522538) A (u A (q (E 0x17e08af3f259f477) (E 0x454ab0028937da50e0817de2d387c9ba90dbfea5e89cd) A (u C (q (L 0x2b1b24efa0a325ca006f7684a25a4ec87d61a54f85f48e48119321dd244224c9d185a6eaa63cabaa1694b6eedbdc7c7916aefdd45eaa175a00288eff1e02df612e84618d37f840e1415059b6aab8ff71f0e3b25ad38cddd3a359dc8ec2994d2cb4eb0d7902924d01ea01963d55f9e97084aa752e2c36d4ad7ebc33fbd9f267744a2a87dafe61ef5bd839ce6ba07fed5792644c1037f644c99f0a5c5d870ec41be54e39b021f4f45fd424373dc9e9afc1bc048b782a4fedf511ebe19c689333146ff08cc31da070c7adf75805cd2f343b9cba006a8915b59381d7f908f3402abbaf4a5f30803894f75c8d414b9781fc91dec60012d2cc5adaeb487e125298489d) (D 0x45a1d58c) (E 0xa87e8e57caa3d5181e055766583e9357c75fa19e1af75a05d40919c9e52238254eeb50fab6410f06d950ffd7bd6a3) (H 0x12f70ebf33317cf437897b581948864370f4f7c98987d))))))))) A (q (u (E 0x80ddb94b10f58364601e6e6edda03) (u (q A A (u (q (A 3161) (u (q (G 0x116c8895d8e62bdb05a1b13f85ef80ceb08e68b4259e1e89ab4ba8ef8a288a120333e4) (N 0x46b6186322ff7b6beeb426dd66e7232a699d0888364cf3572421e7243424392f277dcc7f07e6b0f4b4cc4ea3d2a49aee9d36d7faf51b43e9b17a1a8b6dce3368f55293d7ac84b089f134519d8e79d7d4db625815ab3f68e2bd694713726a70557b14651cace4e9de9ba5388d0357586e782591d3d5a6543fc93417c4f5f9178793e788362d88d707ac4148b4acfacea43d7d54f5a53914fc3ca0d8282aa1ab05be561e45f8e4944a0d777f2e0eac1f8de903650940aafeed6367e79ec3930dfb0d14f5f539c6f679ca2d295a9c4af85dbfa3b437336387eee3bf43146ee16cca0a7eec0433) (C 2446) (F 0xf2b396af3b2549a7259ae40b2ee)) C) A (G 0x23d76b8291d9cd04d62fd72ae68fa3cae5def0df5858d47383c969af09e5cbd178fbb16e7001e436ed9a3d736b5903abbb8300867545e80649dcb49ccdb874acfe04235a5a82115eecf1ef7b9dff2171cda660d0d58b7d)) A) A) (F 0x38b9cdb78c8f31080874ba667b969b09780f3bae9734c4cebf87d7077400baf45ae7a28cdb401d137c57d6))) A (G 0x179ce4527003b6877d0fe64714ab32b899a78a7d5e4da6e2c3e1e4c9b5186c1a6ce6dfcc4540b20d6ce38fefd98f69338cfc27a64d38e4c6eaf81b0f71faf423fb006dd2e86ed5f4437831382) (G 0x934c297919752867744e77d97997c4a3832cd0a3e0f03efbf00454821bd0f9c3add61edb8f0dd92568344b48c4f7d326556ace9264b5c8093f3018b9cf15285e98a8151da1991919f91ac82474dda4568e6394fc95ed53a923904ece1198a914e4a5f275a2ec39f85205d5bf6cec52ee47bc37a053cff2121e5f65b82505077e0f816be007c7536df157cee0c80897fdd1d3b50fd66ffcc9a9fe0e5e8228ba47b1a32b6be50f1854cfb9d0d6c58fb4cc3841a958be4f2981b34af1c19b021e355d91aa93f6cf60e0cc54190dbe14a7a83f383dd2488059c855c378a8087900af79366577bdd5ad3415325dea9ed9a6e0dab23f1601ec1eaa6f68ebb798a6d1e8a891b48cc58ce27c0a13141a0eae77c5f665e3791138399f769ab924c1464e86aedae34e7555e477b4e9ec0f8c71c9df18fc64cb5f17443a94736f4168d2be59d7e4b2765fe052ee6ca6a2beabd2176114b2184f36b3773ec0aec760083b)) A)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T3 : B 7 20 :=
  (u (u (q (G 0x4e0fdff1fd5e330aa95f7f664586c7ff155ed629d2d3c6ac4c8ac7217efc952dcd4f892a52641f1e7dd3f5f58fe8ffa1f820a97acedb6f94e582cc5d618c368cd91faff5e104d0393fcc356b375218a485c98c124818e1f92aa989a54016057ac882c6a61e95c794f91e98c3602c3cff6286501ae01c3b39af71890dc81ec3fa0d9958628a0965fc50ac9b01524b3d72c0e41fe39a) A (u A (q (K 0x481e3435558cfa8da96b404ca169e1451e627ba73f3d1eb7196644cbc6a86275438f27e5412964f828ce285fe109cd0b6eb16e37d7cd0151374679afa02632b6c40f58df248312862e5cdc62e5e5991a3afed8de66ced2f8f5207aab3ca6e5a0222c1db2a61d10d7b952a3851fcd357ada8bd5) A (u C (q (C 62986) (F 0x771bd107c75db6e2a16fed03926ec3a94c8511) (C 8011) (q (F 0x1562dd085aa1477d7ccf4596bafe33fbaf946ca967da21d8e0d67a9079bf42c8892aaeb858b61a8c76efbcc816c3ebe354806c84d06ca2b76f8f19e5bb) (C 29139) (q C C (u (u (C 3074) (q (u (u (u (q D (u (E 0xad9c4) (q (E 73913) (q E (F 0x1044e1630) E (q (E 1458) (E 1458) (E 1458) (u (u F (u (I 0x2f7d5ab1c3570b43b) (q F F (u (F 8072) (u (u (M 0x40bf99267cde227cf4b47dc1a9b7eb0280) (q (G 932) (q G (u H (u (M 0x50ab23d279e14ef5b6151f9f964b0e9773a99246b91753b62b4483c096123c55a2de6b2c33530ff53aaf081e519e84806f5deb98eb9ce5f6689610550fa9282) (O 0x1733b3b9534b20ba7213e106e1207041e13cacf86967dc635cc121f89e037f0cef209d43fa12cf1ff31e974365f6da8a6cbb376791fcac6cafeb4c093848aa60d3afeff38094923c83b16b638ee34147bb64fc0d9d574c58b0415091a6c0753efa0ed35bda397d0272947347ba02639d95c11cee1fcba4469690c159be10088459084))) G G) (G 932) (K 0x2832802625c79ddddb6114))) (G 2083))) F))) E))) (E 1828) (E 13181))) D D) (E 0x808e4a1)) (F 0x22d849ac551c0ac2127c)) (F 0x1603db4a236014a17042)) C C (C 3099))) C) C) (C 0x3983e)))) (F 0x2cbcb298145618890622fcd204b4a4c890a71d))) A) (F 0x6dab968eb14609753d2ade0f241f5529979701eed16a35fe925c2ca038647d41b8c9086a1128bd32d69ae270077f1b63afa83913cfd81f7043f)) (u (J 0x3c96bb3ab752173ad51575400aa9252edf7eeb5695ada4ae719831e58a846f82e455f0bd5560fa5bc6a4175b3e59b4422c11456c0cae44e6943e3d5088579f872d0380e3cf0527b38bdb25437124e23ced86ef5d3113595aa93f617e966b5835e85b10293ec762d561bbc37358dfa6eb93cff5dc13596af9d5fa8743e36d265f46a781c770391b1bdf60346fc8e3eae9632028426d1baab7a1886cb77bf21499cc1a2dfe1968f829b6c44587c82199efcb8d6d39fde8e9344a80b0bcbb95ce5e0b90) (M 0x6e42c84d6dd7e831e49b20c144b3342783e382793bb0782fc0eaf41a1168d2572002db534387bbcd518d1e26044d2b748f96ef634b9481ed230eff2a6bc470f90a5b3c62277e28382e2bcd7f00d02a3ac522f35534b8cbd70126cbd8d03585e81306ff64d2debea6c329e68af734ff19099e738a34c4b1d215cc60041b1f2d1505502e68929f69de3ae77dc624e3cb78684abdd26a3020c445419737262cd2d2136598d3a93675b143fb6a63e2dcce9e5a8e646ad25701d15c1dfbab31a8d9c8cc573c5032a58f2e814df74d173f814977a2eb6ea5e668)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T4 : B 11 43656 :=
  (q (u C (q (D 0x7d87d5637b4ff) (C 0x28008b1) (C 2446) (q (C 2293) (C 2293) (q C C (u (u (q C C (u (u (O 0x4b81a07ffd232939be9ea48773223de3425368131785d0803e28fcdc882d923ce3507c9fe36e58083754da5c2636d70fddb0c37f7f0ed020a05de63eb8cd8739409b077835c5971905875c9a3f3001b991272820204537e015d01571081c955cb32ef3162fc52c96c82e03c83e6e59f1acff956147978bd9caf9edbd34358b1db37dceb7d29450b0897bfee1894eeff150d334c6926c07d93cefa17956eb9eb7f2aa5ce3145ea1ff7c5bef5963753d9f62016bb0a3bfd919f401b8) (J 0x50b7069729a595a002aea341af2238cbaaa093886ae6ccf80f3bf1b29b7bba024c10bbd6c1871d43ff5c6272b)) (H 0xe460119e7b51a50437cc20aa5e688fd7d5048d887442e8b0f2)) C) C) C) C) (C 2293)))) (u (q (q (C 2293) (q (G 0x167becdc77abea5e3353c6f54e9e4781a) (E 0x1031fbc80e2352e3) C (u C (u (H 0x1177fc064dbbc931b6d93f9cc26179e) (q (E 0x133558093b) C C (u (N 0x10f53e5a6b1f9551db27763f3a62c73bd03f3c21d3e76b1874e9b18469917fd4d83f705e78a8a202a457748f5d80b212c39c3816babeafc538058af013e9cdcd94da40ffb246d731ae) (u (J 0x23ffd1e822ef044e327c67e264d3af3f5fea7110a19d09928b7469991b) (u (O 0x29b1411f93a8e1c4cac2541c6195a8757687f053857bba3522aafcbc4584c00b44c34f73c246e7d6179a26e5d9b95789a0c7a2a8370fd65bb93af86154ccc9bafbc0af8b728079568e6a8e1e13209372feaa6be2921675edf248c43171d7ef6d472019b020aa3) (P 0x16e34df09226057914a75dc15af375602d2c6fed1d699eb7d84f337842dfd3a51cf6c167f77b5bef39b6336e4fadc250b048a4532cf02533e1a9f829911af81ffb0035548f3617fe530292e519c0473223e612fe79e744f545e46d7490f23527a6264ffd4f3539798a1f0066a7208f8593844b8588dca1bec8b24fd98d7739db726ecf52f06395b71f563a48)))))))) (C 2293) (D 0x7715f0)) (C 2446) (E 0x77696e59d193) (H 0xbc507273b3d0444a5e415e8766f962968d900521ae4488d49fadaf87cb4e3a60d046c57ad0c59ddb90d16247f8572a41af9f2a9c35db8b37cf7678a9f32ee452d6e5a676949723b)) C) A (J 0x7c3320326dda3e3cd98ec734a5c64e9a7486c1fb68784e4420b0d781ecf63d094a928beca1a03c961e1c34b8dda8a1cb099af61e582e14f640afba7b03d07d9f999ce9f6ec1b8a959bc0d71a00233d06a4e96e3bc62f463573b8b351ea00aa6140b8b42f4e8540cab3bc84b39d2b50706cc9aefcc828123e32158b9d91db724794fc12c56b7452aacd31d26ee4be81243d4f13dc8b271d76dad419249ba1cdeb1e2996491cea8bcda3545d45de13764ae5bba398032f24d0af8e330c2711f92ea527cc4bee5cf34f64b90024650d5ecc415eeb7401bea115d37e4d0d7d33c90845b267a5142f50b989e9d5eae1))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T5 : B 7 171 :=
  (u (u (q A (u (q (J 0x218e4fbc2bfe0a1a218a2e4740751fdd725ae1c4c4bf9a74de6093502c01bc490779e6a6a9d19ae77fbea8eb17b100521c755f0189a127a8337b5c2e0210bd10c4da9ada25d1b12fe93237b64a1294bb4fd0113fb70a993eb6e9393119819eb5ef9e5c93e576bd2171d9b8b7fec2c8afb51) (u (q (J 0x451a4f7835662830252f1c414eb92aa3c586ca4287d0018543181f146b3fe68685649cd58037f376224f91d944017ae3b1dc80e5d17473eb15efb17bd04ca05b21c1359533e72caa4223e88cd6018f5cae528503ade91ce39f47c82ec7e52d879c4df3dba2567e808c9a392ee62f84425ecd028cd0c2dd74304af044a40b0d91c5cf5c4f71f67dfceaceea75697fccdfd181eb9af2d20fc745d7b7521c2d4b9a9960bc8c3f085990540a76aaae138e928b670a55af30d2a26aea7f14e67c91d4feab3e8726b8ac8efb08566488011c5cb86c819bfe5770ebf194cd13a9ccb69ae19a6edf89eaf0fa892eadcfb32db5456b9bf84c52fc1ef961cc12698869c442982a8da9c20d) (C 2446) (I 0x115b579fd1d29f221eeb8ddedffa8c4ddd2e364b06166bb3ce6b307360590c5212adb1f87fad1526e4bc4a57601d93752fa16571663267244be73def7b39cfc5cf07dfa1ca9ddee419a71f4e57ad61bf0d99bccc2533e4ba2073a33637e4c649157c9d79f4cc75fdcaafd27022) (F 0x2c575b266730ff0026b3e6819d44d6f1fa)) C) A (K 0x31f2bdaa943b6918460b3d83e98e57580c197ac19c838d0ab09e82ac22cd54c92d1e9eb54aadc63ea6fd60499f7900e5f62520b6161e1859f858be96cf4edd284d99ccf81f01ea88d3be174c4c1a06199914395bb44e407466cb2eaf1380f680594c051e80d351d8af0787890a429c8626c25c874b16d886103df765d20c3998d0a9c4e5136da9dd0a3604dbcc1f0f2c702aa96194d14169e85ab08708bf1c59fe934d248c0062e75f4b4b507ee112ab6d5166e36308ef16db068a9721292dc5edeb2e9571942e45c94902dec5ca5b0f6dec9b2ad73bc74df474601ba7e5c7d50dd5c720adfd314ef72320ea76c35a80a4fd7245cc4f96309f185056b477823e68e857607499f074)) A) A (F 0x1032cd736971019be88361012883bb94e6756141531e1d7fbed932ac9f64ec30e6e7576b1d874ef60fb2dec9b14c17f4a835a37595db68fa52b11aac0c83ad3791a7466e6973eaebef4fe0e09a0d8fb69b3)) (G 0x6f74dd89f2cc35a144cf9e815849675314e40a5261727805549d151a50d42e179269a3b04fca518ded0c8e227c14aa2601abb422af97f9840793a13e1e9bba4a33b575984aa044aaca32886e5847d9234ff7316a)) (u A (q A (D 0xf91cc26da9747e02d044b319b250913d6416eb7992a) A (u A (q (D 0x2c7bb9eb8d935cb87550) (K 0xc77e8e634e3dbd91f138ad5535661d9012379db2d2dac782c9860a88a0b858ceb0628ffed840eefa0c03b68e58b8814f351a645309114f927d3ecc10b3d65a1d79bc74551a05adc31e383e1b975c59d35bedba44de43f6ecec79753e93dcf3b9dfa8a1db4c817cdafe08d49cb03e08a6c6b36225aceb71bbd871e2dd9053f38236f0de74002142efb4981304ae69a40d340038580eb9eaaca8004abc632021f3f1b09b3bbfa7d8d701cf835bbb143fe8503a51c23f8684c696684f273b035e5c4d420defa380d2c7b11cde41b13147c2e03118e04929f420a68bf9a0114a93aa4591ab6940047789d1861300a49f878c1b152ab1bd005198d5fef17749d9ac3c1e5293708e41f6f933394530546273) A (G 0x690256515b3e04b96a24a0bbd2e647cc5c60692b662c98be83707d89df9f4ce8395a1c598c412269f0fd2f83daa5f))))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T6 : B 3 0 :=
  (q (q T2 (q (q (A 0x9e3d6a) A (u (u (C 0xd062e6) (q (u A (q (E 0x8199769037b191366) (F 0x817acc453ef676595adc31817b08a011f2299c36aceb959f43cdf3d5cefc303c4a168a) A (u C (q (F 0x92d8ff6b51195b70be17e) (C 2446) (q (F 0x490b8a51c255892ea) (C 2293) (C 2293) (q (O 0x1899af63507345d0ad8c74dd06b3c57338657d201f994b3a51e7a7c1a6a2b582e7524d3932e7b70256153b13d7fbf014ea07921cb81d0d3226a941dedd9f0162e5e5b9fca7c0838a5f978321bffe0b1e2e120e95d70d8b8672ecad092b55dce76e464f978d512c4f01fb5766dafeffe25ed06d762a7311619dfe8b7e6d447ffdfc8ca4d5c6004fa527993fab940c301f53acbd5e5e3436051ca0647d7e233c9) (D 0x125347) C (L 0xe6852b6cf7c4f5186bd3336bd8657cfc17d21e56af11e72aa6edc7bbe50c7a09eb8bdc50d675523c99b0cd1efb6701db9a6eb0324f7c8793f433))) (E 0x17cceb17ba3c9eb3b4b1))))) (C 0x1dcd4) A (C 0x2eb9b547a4bd3fa))) (C 0xd77dbc00bc)) A) (q T3 (G 0x6a9b61900ee86ac204df4a2de53c0e81ec454d62bb3cd3a326a0264f06801024b43202436a3a0e985db362aeb6c94e420e80a7c1c2b1d4475396c83daf09db36eb7ca6ded5a2b7ba055a5005e1b593baa9be961a22333188b18575edd8368c54fdc6f7694b886eaf20896e0a5dd2d743c186550b0c34ccb91c35db3651dbe0a28f6ceb116acf30787) A (K 0x11340a6eaadb5561bc837d76f78dbbfac8b49fa417d7d9bb610cfb49cb56ff0f48b21c3dd83e9865a2557f16b3aac02f7e9e387dc0602330666c7cd44287a)) (A 0xa159e5) (G 0x113cca4c8f8645d893523ed99d2ad76a4d8e76a7075c649161c4e783ced16711e1352aa9bbe3f77bbe2d79acda3b7e97a5f1eafd625fe943f75db523513196661fa98e43f75a7de5e4cbd9d79ae66433e080e4068f5320189e5d4aa036a4e44cd0b4ef8ad4f60baa202251ceb9922cda9e612e74b1b51b62cdbd8e883af1ecca32e568f421c6f2ffa85c8b94da230c41e1475e1d3d44c42b5520f138c65737f57d18a4da79f6410f1645b737684fb71746e77f43ca5419a31719f63eb53d5278e00d49c9d19b47e6700192535dbef2cf3d2eafdfaeea2e801877fcc529412bb429b456a716718fc2f9d2d83c1eaf73522f142d742b3378595965a4f24acefa3ef5c7b7d95e86e42a65b42e8)) A (I 0x40a4c9faca9ddb71c0a61dab751c91510e2923f51142866806140433b195baa45d10b34739d7f8ec04fdc786684b2ef613db9f5c597513d3f47db8aad4430e4daa0145a7ca96377ddf707a5b6adff9d630b2d901c9f84fd9d36305b9bc7c36ee3c443a9ce96c24314d16087d6eeef012cc518877bd9eb10e0402be01acf03e6bf5a5692d2ee0009c431562a942c3074e57d3e0433c030a66171ad191d00c31ff9ae9a68d17a9b4e06700a642d330c1c60616fafe00a9a44b8798930608339aa66ec14440a8b5e272e5a39fd4803ae390aae246979d4b0c9cd2c013b430e0bd9b9)) (H 0x11a9dd1ecd71eb8f32d04f2aaa4a7e69fbb6e21abc8d5b7caa2c04e2ac46f47a0eaf123527a34cafe929e2da03831ce6344bdb6933c3d44150d5743645f5f58fe54c808ef3d54aa27d48326589b91f31293ffc94fb3168472aeca2bbbbc44cb41851598f1afc47df2ab4ba5ba30b90066a16ffe1482d43af568ff50e2b6a04309bf769d497228178868b9e8ca2a1dd1ee80c44ca56fbe84c3cb13710b3904c9fcda6bc8a6d116755ae6092a19b1254e767cc5d7a90c7fa8fbac5019b6a6d6f162cc67f31ce7683d3926f4858d4d57254a6784675bf62343bacdd35a5f99c296fa2308e2648bfa0aba10dcf32764d549b2) (q (q (q (u (u A (q A A (u (q (E 0x821ea8190cb66) (M 0x19216430ea096f9a02fb47437c3270dd397417865fd1f37802c1bdc1af257965fc18727ca031c9c4e79303da8bd6ec481995dcf979e113c126fc62d00e2ac247fdd599343f644ad77d2a90999ae2126a473a9a76ad2d11a873d3afaa6c48ca618f05a6b127568f52b0d59dab4958123523fd0c96326f664d9b47a756424bb07d79d566840d55000f2807753ac753b261e4bfb19fde7abcfdd29381dd7819c1141de676560b161a28172a262cc4b20d63a4e03c3170d5beab6dfdcb1e1da18568d480c2219d4436ff7ee5fd66e44df3bdffc79c5bbc1d556b070dddda79087745fd96e3a7a4955d81530ea857532e5ab932c37b3edce315e) A (H 0x40450e1b2441079a98aa9732a48e5d38e7823272c8cf6e29b1b1e2df79c60b823e538039ba845388ec09cbb3dcf9c23d88e41e8b798)) A) A)) A) A A A) A (D 0x4ecbd433c3f7b964f90713e437e1fc) (M 0x376ffc385e212952274bc843383590a6e1198da8bfbd4d5e0b64643a7425243ba9364cc9238fadacbcf74475faff945b061b2ee137029930db4f0b025ad671beb4f58d533359ef151f349aa1f4a56cf7af642127668208733064a687abea8f9b2bdc3e640c28802ea885383c0fb20e1bfb018e88d8b834d498905db2200833b56878f4bfcc18b7dd3af03994d22673a9487adc6c42c5a373eb219a0fc3fad994f6ff7f0d358d4f5520fd6b77e0e4caa4fa328e2076bbb244a3c1537826c4872e621f9757cff7806663ec1f4ec07b0aa1ba8f717796d0419ddf8607ac25ac1866f91109ecd9b08a10e968127e17ffcd1c68e0c449bcaa8f25f342b67641ab441b387cbf3375e8bb)) A (q (D 0xcf491538ed77b11f9e8a41052a3b4a7f2ff9ae4b7fd) (A 8162) (q (L 0x1ea5908e56579afa74d59225dec74ffe545f4951633089bcc77cf6c615087c3226d0d781d868bde79dfe9d5093e40e372ed6c8380055d605bf89128bdc2b625407e78ff9b72406baa2aae4f3b85acb5b1599f387c635402cfe71429ce374d93dfaa323db02d94a0dd72839a16b3f5fd92c2c125e35152549e4c5e061947d4757c70dea8939b9bf8b9b88ec52aae24e90997f754a07441d03eebd9999a3901298c4e204df3e66) A (u (F 0x74283fbd4eed103cfdffdefad3fa381d51ecfae69) (u (q A A (u T4 A) A) (F 0x2dfaa61aab97b4b8236052c9133e3932ee1f1a8758d3210c2))) T5) (A 8761)) (H 0x18f9f02f6b34a7051e32ac14b442709cdd1967b8d2ac47313048c6bb4b9f3ae83939e5a16f303e88bd3af4c2c363a5fbd16f8653045634f659fba38c4491515c9f27cadfb95b88d4905d611c4ac632a93e2364bb30c089b992b4932404b1c929fbabc8bd928eb64f5fd64dde23d016e49c283541b43f7e375204fd2cd4e2b19894d1459a80adb8feb5be0c04b1d522c2d6029d5483cdf37a5566b7d2b351e0052be31e3098a61b7c586753a15699dd2352f62c55cc42607c10ba15c0aa8f78215ac7340fdf0df2da0b3b9a757742b8e40222034531cf5581404cae2a0d988f3f5bacfca653f0616688f5c189052d0)) (q A (M 0x882abbbd9768dea1af50b2fc13789d9815c6ffc9c498db5a34cfe5889e0754680912d1acc7af21dc3b38f816b82ed35f417f1314ab7fe1f78746993112b122af93f3f88926a4ee313b131dd7659e54a07c96715ddf36fb771b9da24bf599ca5e6fec9c0311a455bd9669aa8224d744c262cb6ac79eaa1bc5105df7f8100b31a9e0a46825727558d93c6e78466c7024c401d43e7f9b865bc8813f86c5d58aee5e9b76d4dc1b6c95e386edb4d4d8d6bdd707c589b3ebb200c728e7b6418a0216dc05400986041b0c7c00e8c0249854e3bb8efb114c1472374e5575) A (K 0xfd1e8fd27ffda50868d8f757e57388cb6f4ebef13f4a3fb09d9960002f21059060a988c0ae9d29f7f4a530d90b5be3e8e2c62398418c3c12b84784ff5d1f8cb20b1c04bc58627641866473d889af0120152bf078c0561f6f041c532d150865940cfb8b7a3134d34dfd276d84100208936c7771936b3735f2acd90f73eaa199f99bdecb5dfdd180b960301821b5e685d1d4debd3aa3206d78b80865148c2b1311387a57a78c6948b97fad1c28e31222daad39c77bf85cedfa40867928d15c29dc3f0f53e035393a1691e06d22531c2389a2a37470539bb8957b6fd49d032a60497387a4c108f38c4784db522c617211974e57023bba6e846b739c29d86749c1939bb3f)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T7 : B 5 18 :=
  (q (q A (u (u (q (u A (q (K 0x9efa684b18c99c7547531cbcf33f0ccce7a193a5566061ad004a9eaf0a6039a478b06bb374b1a880942a6d8203c43714) A (u C (q (E 0x102a8c1cd791618d752) (H 0x1a1c81074f3595ddf6f8ce91f437663f0429) (I 0xa0ee865509bfe135f77e626122046b754e45f12660bb54d116dcec363) (q (F 0xe7b36791a6d454c465b1e0b0) (H 0x37e104fd6ab26837e94c5db66b012afc87be2756bd62b6c4f76a6f0228f7796fe0eb8b3be) (C 9494) (N 0x3713cc05b90d18606a07859abb81249a35885aeaa295525d1e2cdc4efde8c077303cbd5ed4c5d2490472fe34f43c4cbe5dd3502723b43802fb8e92480de61a65306be1e456542b8d1481096a48eab97615b75dd3bae3fe449c47d366139c9fb9645bc52dbcb2e0bed69babacaa3b745c1231a73b6dc6d01926cfeee80be911289b8d65b627ea626a08b60f039301228205cfe4f9f2e9c9a2f128e1363f5888f1d6b5c00637a14d0b9f06ee4313c73f3e140e20841e85c643a2fec9116c4ca9ba5a1d5cf899230190a91de)))) (K 0x60cbc1987d313ef6da47e734ff3bdec0f186ff7f76d714c680d7eb2b2e16d0f998))) (A 0x19a14) A (D 0x26a0454995c)) (C 0x9316e113)) A) A (J 0x2b86a000e4999ece9222e31d98bc5218abe1ab26398db0c80300d260c762368ee14798829993997484091ff125017a681e7efa11a6c8fa692b2c21f7)) A (q (C 0x70c1c5dd22) A A (u (A 7940) (u (A 0x1a041) (q A A (u (q (H 0x82350f401ee7ad94ff7eea8dd20c098325446d60715) A (u C (q (M 0x91d5b9472c5b8ec11d0423ba4461479d592b5a51e67dd0a1a8b7c0aeb471e6eac81364f090b503170b21e6414b7d21d6017410108ec24610ee) (H 0x2469099b9a5d242e336933b0218321dcf2dc6d3fb26d317901bf626f76fbb44aa3002e) (F 0x25cf8d299eb30246858c1bc903f7) (O 0x15487b9a338b8a24df9acc356e74fee36fcc53415803aa8404ebcc13aec612424bd149d6d9d7e31f7fbf190d4a8506090b23066f69aa5ff3343c652d5ee7501e7484b4ed29be2a2302fb1629c1df8a41a7ff26f3ca903fe67aaff36c6c7879c23aa9ebece36c04067fffeee110859207c75a215827503329d72eddeed61d80edb2db2513a3854d427cc1ab936581edb0fa9b8aacf7540aec743ec2671))) (N 0x9ae4c34c0269789027daffb3c3d5ba34981423f31fe4c35f30fb932ab2061d33c04f27dd5d88f2ec4622bbe96c4096bfcedc8a1c2a68c150997a19d8a23ab7a86c0bfa939656fb9179e96afe80556c6aa5718344f5fe6cf89921541053d814253cc03e5040803eb6811636eeff2772ee7a487e1af70c58359989b163c2773704e5b932b93fb383efee89a5635280a65a657d58ade1d20a8a8c8001d3908550a6062053acf69d1c7)) A) A)))) (J 0x1350a5de8524e203bdd18fc46c9a98dac92f95791fd3fefdc60901bf7fcae4b2d75a0eaa6692c793095d87207276e))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T8 : B 13 1310732 :=
  (q (q (q (u (u C (q C (u (E 0x30c3e0cc02ffd3b20917f76d4af2bd03117) (u (u (q (u (q (q (G 0x1913e182) (E 2009) (q (u (H 0x81296b25933adf6d6822ef122) (u F (u (q (F 2304) F F (u (J 0x34bdc79e1aa2a6d96d4ddcba5c9590d0c6cb) (u (L 0x29ea94395c205ddbc220b140b056) (u (K 0x1050a5bcdf53303f852c64aa34ac10144115f1) (q (G 28700) (G 932) (q (u H (u (u (L 0x1d36d590182882b07f70d491c16c0c90383e24dc8986f8fb6ecc766d5c8480967bd4f08f3b0942b34ae35e70662) (N 0xc901de8080ede59b7aac1628e4f3fe5676122a4bf079b2ee05c3baa82bcde5de4e444beb14d9a2454b146b6d26c3f3855f4427aac4370b6718133e31c13b1dc4c8df1e3bba193bf5ae24b0c851c42a026971cd133e061e413516b2623c9fcad8d8aad802307a1a2b927a484aa23bf38127070d8b5e3d9d00cafd0f1d002)) (M 0x2e1c263af6b24f6f1cddd7b0e516ad72e63ab479948c9293f6fdf459b459f96e97bf64547881e))) (G 1497) G (G 1497)) (G 932)))))) (F 3016)))) (E 1458) (J 0x22525ed211ffbb4aa) (E 1458)) (E 20771)) (E 0x282018) (F 0x8c28d003) (E 0x6d3ae)) (E 0x22071867)) D D D) (G 0x3881031e727ff905cc310561faad095)) (J 0x19fa0050c78c04e1a6429c0ad15153c8c49fa1496709f0522d75a09286d26b6ea7e0a69bc4e6892c1e35e24199918ea543f))) C C)) C) C (C 2310) (C 2310)) (C 2293) (G 0x17752238632b9bc72df30b37e20482d1e995a116c8decb1549381c6273f38efb0fe) (D 0x200a22c8)) (C 2446) (q (C 29139) (C 2293) (q (P 0x2a1748f0cc01cf31f38c21722fcb3775894243e8f3d0238312977f27789acc364be188cb709082d4c3038463aac7a82bf13848c50f87d8648d6cee053569caada8f0556a5bb1dafe9795e075dacab88c326885ccf7e2589e327b450a954ad1e819ceb8b07eea473a1926d6a9a3898ddae3deb7326f04b70f290c6628ef6db23d5a278844cff47928b64cd8e450f1f0565890b55b9b0ff149186418d01564) C (L 0x105cc3187eaafa8d8e8702130238767c63a59173532ab7f254770f2dac9f1e95bb78c5c989225be38aab48959c98e7b1b1a5e38fbc6b753ce7c08a6d87fbc65283eaec5b1db86b9c11f2101d1866424174c13536dfb01307b6dade986101f17c3d3c663bcdd2165894a1a740ded80df2d8df9727e03699e33e3c923ce785e7464b4ea3c11e4f8e41ac4c9852ee01c3179dc5ebde8c1b42c86946f28930eed884211f0033fd58d7753e35acfba8010c7fe11873494baaba1f5843fc46051ba8efbcebf648ee17041c15666609901aab2f2bf11c9b532cc15557211103bb1170b5ebe584e5c12ba0c207ee47669) (C 2310)) (C 0x6e7bd)) (C 2446))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T9 : B 7 320 :=
  (u (u (q (u (q (u (q (q (J 0x1706fefe00739634c5d3dbbaf973f97695eb7c6eaee525d26c0a91e84bc7ffa50f3a4e773016f1766c740120c875704b31c0fe0e89c5fa0983c00b9037c4470a4fb5887f99a693cfb7bbd2e151ccb3393b130d8088f5e7deccc52035c4505674208fc6b233cf599325efc09f8dd51c6b6516601dd8225039f62a7e5a0de3831584d8be5762f935d3eb00926fc50d3974d997ecf97f145157d0dffafec16b4076366189850fc5129bb2914cb70387dfae2185bcb2e27db4f106b00b6ffd9402867f92627d6420b2fd78a7e133b8f2417cfe54474f2558a3ff221ea61736e70cdcfcc07293) (C 4241) (H 0xd0a198824f211c930be443500f6a4e9402f414a55af053b2633e1662652d6f5289e632f6524c1e3af806e9c1b203efe0f4b46950ef5076f18ed09d3b3636c4fd38bb9b4269800d2593040ff92e50a292874537be1d28534fd4a05737a719651a863c4bdd03dfb5d4e50bf6ca3df6ff0b8ad264a65427) (C 14376)) (D 0x45573e51818ed87fc1d7d8) (G 0x1cc497c043ec2cdd7215f73542b84283da12d3cf0bc683636c3021da4517f868ac91a8a71a14d0e817f2a485bdcdee5caaa98b4a41d9013916b34cb438de94ae2cbfc06e0dcc8a7d872653cb6cf45794d19fb47ce97af1c01db13cf09324a4c0515a7718431b29d4e715943c8ea3da1e0adaeda600868e1a483f767a2b42eda5fa7ad29528d6fff33ceed896edd1e7c0a2f46fca5c8990d2b56a7ec280fcda8e959fc491384a45f8545159bb506640f17bbd175df2687ee5a213eab86477e5c0f8c400ab58a4425d303ab924f3aaf2a7ec0b893f57971038cacf885c1f17fc11cea76c1acc1c60b8c0d1ad14e2ebb75bdcf36aa06b011511a55a3e070a413e286a831e) (E 0x31f3ce14df57941bb9a94eed2252e25289e50b8b4cd34bfba297bfe090353d614f1d60c0ed4bfc5c8f80f9)) C) A (E 0x373d7b6ed6aece0f852e9f34bbeeec5f9c6da124eba5d072d705eda9db5785cf5f799260e69f1b0febf772e4339c502c9383) (u T8 C)) A) A (G 0x47c012252f935df3a7a1619f3a6cde4f85c56c14a6344c91ffe9d3ab5548595c0e832147a592d499b72b302fd02d48667df8e4798cd5a4a14f662f12c4a4e1b6eca283e168eb246fd1a53d87b372dd2ca374fd8f5eec7e6bc34219af226129b7b225c8294eac201a4a1) (L 0x688619f378103a0b76e8890cf5e7f91bbfb1f814ee2073c5b38ffd1c78ac873b7389f983f52f7cb52d85ce9e37c927e00ff6976ef3bac54c03a7bfa9d75da8cc0b4caaae5645977ef051129c1bf87d9dd9dd309286743e36446f8ef6a6bb5b)) (q (C 0x2cb9468810013f9b8e) A (u A (q (F 0xca5b64f18706a69c9255215d2e5f64f9c266757675398e0f8a593f1fc478651eb805af21796dc0b4a5075cfd8072dce5c5aa3) A (K 0x72171cf8b70b5119e04c763599f45ed55eff83814da637c44b262305bb4a8b243fdfb5e0405e3d091ab35f0785c6242366cc034ffdc808bea04988313462d0b0d2069754598891200702df5d835eba236f9febd68b5bc3b8b6d358736a3420915bd229b4dbd1dad7ae6587983a13dc367f52ab684a58b2f2c7f6b4811018f454d88cac42c41c14407661b9ac0951983e8d31d8e0d8c4c1cb7523731caa187b390b5db76a7f850f534ddd01dbe0c4449adb12f75b508fc89fb1a92b713fe40996a5054e53de02ae3231aa5f59aec7fdfe0aabda6a5d8ea235390dc5b25ab6be26567f2e77d15c140ce) (F 0x7af109de553ba91ffd5300639302c7a270f63c183981cdf02ebab))) (E 0x19e4382b7c68b2cb))) (u (F 0x6ddca6f82b71453042c6e4c1a76fd8f4edd17009916005d0aaa8eadcdd9572b638d8118a93425caefac005cba6b36844be114ba088f3043b44155a3730fb9) (q (F 0xa6b646c1f278a2fb6a8a24cacae9a268e1d96d69f41a203fd1c81d62a0be2ab3870e094d1d85885278ddabab658ceb5c76dde8227d68447175dc593b1b1d6db758a892d1f9e2de16f8cf9a92c9a0fa299bc95967659443c846b80a6355aeb7ff823f7c6e38f8fdf047545ca9d6a1a76d0d9b5561e7741c4b4caa3f06f9e10) A (J 0x14cd18c53dbdfa6060a971957d14ffce0fbd07457a71a598cf1dda0bcac4722995ab378b75cb37b46a9a4d58be0de43f50ff823f1b443608603156960ea4b44cfb9522e6818bf6baddc97da73c060d2cc8640aaacc705fa6862a32242105232a3f4a2917c1fe729fe450a77a6c4b489113343eb1ec9a2ff765827d334049b70684ffc8e21867aef73f8ad0ad0ca380228e82f9247a2d7700fc5157bec7f2d499d0155f45f33250a8514590285ea2783410637e12ee33658be3d0f45ababdfcc4d06ece233353a91a26bad094d14edab4b614997752a74f10bbb40dda0dd6b3329c8580608434cb494a3768519c51b2ee5e671aa80d8178709b11294a23b8310d52686a09aaea70cfca74f86b5602e6b995a0585902e52e95ed2004f36d78d2bebb683dab2343c2895a9fd4129e4911) (F 0x1f728a91d7510b0a17aebd4b19afe8507b5623dfab9221418bf9c4f3e65df095e))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T10 : B 23 1408756263594 :=
  (u (K 0x22c9cd9e386005678338b0629d7b5ec2976f7e1d2789a9c32faf877a549fc888) (q (H 0x20082eea72aeec6073) (E 1828) (q (E 0x2c8633) (E 2009) (q (E 1458) (E 1458) (O 0xead73815259e30a475dce77b1c94a804ade5272553d8a951dabc2ed926f0ef3b466efaf11640eebc1afaec177e13a9254fe9f0c9d99be1d1de1feb13bd4a6361acee601838d03ef45d29c0ed386fabb9f0d019c0a1901198b08ff1f595663d621aaa962a7fc4236e17f84170a997906ce4bcc893e701770a4dde48c1a7f2024b53ea) (u (u (u (q (u (u (K 0x67734034e1f536dec14d9185057ddd67aa440cea749) (u (G 3888) (q (q (G 1497) (u (u (u (u (u I (u (u (u (q J (q J J (u (q J (L 0x72b624e7) J (q (O 0x1c4105aa9177970fc) (K 1431) (R 0x1a8fd3a081f8d1ee85c89b0419b4b49e8cb75ea9f8e7eb00b1c4b3436e679429d42b) (S 0xbc624f8fb40df17e790f0237f01f60a397d20e375f17c95f8edfd48dc43c72f55f54c988f6e2e3fbb6cfe03e25ddfd32efd7e35860afd5917def0c2ac730c0b2))) J) J) J (J 1339)) (I 2559)) I) (I 0x9bfdf))) H) (H 1798)) (H 2425)) H) G (G 1497)) (G 932) (O 0x1409c9d0f48ac69a9453498fc1a1d957ddeb78cb870301db6e76323ee8007e7d75199da75767dd688395ff4900dabe0eb2689fcc1e03b442c012bc32da4a96e4a6fb134a4ae424654cbb953f28911cf9411a9e1bcd502a5b71a474c8f5973389dbbd7c3d62a0cdfebad6c828693ac06e543acf593134) (G 932)))) (F 2420)) F F (J 0x8851a28272305738b01fb571104190)) (F 3016)) F) (G 0x67b64f1))) (M 0x1f3ef558e54dde9fb24c7124f637ce336cdb6a4fd731ca03f4a657a741bf2f367910007652d750b7c8ff604da6462ec1acda52068ee40544ba04c2f86b3a754bc475ab818a622da75d3649608e7f977b99a02825cdd1807b5a47084b83f5)) (G 0x8a6d4c1013db)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T11 : B 13 1343494 :=
  (q (H 0x485fa8a980b325158c5f31bde895404974ea6924853e6b799b880dc39e652ec445dbce3af632fe7e09d251e78155baf711eab2adcaa71ce7c957f1302657ceb3e93ca59fa8f75017e2df06e7183edcce60cceace1bb0ee93dc3b0ac785c58d854f5ab0c3f08fb5896080f1cea92fac6ffaf9709896b5db5f81a836c8b9b7051f464ed4be7e859926a47ee554849ded53f44d91231683a1bd420ce3be9f8d1419ded6c3ff59c) (C 0x27500ee) (q (G 0x3cceb5fbe59945fc797ad60b5200c16b9a5796c5aef06466) (C 2293) (q (J 0xc3d2e776f84ee447b3a3e0c894d5ea366761fa7934ea9b88f8c507057449b83e120e97d6d87dd6ae2629c1b09dbf201a54b2136d0af6c6e976d40c1) C (u C (u (N 0x17089e2bebe8ed721af30919e137886057a3f32c93bb1d6967c8a6e0d2a4cf38d332a7996af11f6943c520345fe277cd76ebf21dddace0e2b714f098f7bda72b2cb0bc5fe2989e63d89fb2bcbeecea7dcfe5d12667880be401760fab11b6599fcab92be7102a36e04b1cc96d02daea72aad9ed76df01f5af123506) (q C C (u (G 0x2ddefd30c87b00651946ab633b7ad8ccc96052ea07ced79de550e7f8bcc2608a219a54) (u (H 0x1a5736ea47720b7b8) (u (D 2913) (q D D T10 D)))) C))) (G 0x5160e334711039d41e1848522faafb2324a2800b9e153660a7bcca2d68b7068e39e0e9)) (D 0x565ad1398)) (q (q (H 0x10c8a7d698439b7f4d8d2e686233c713c65f72abc25345) C (u C (u (H 0x23dd2c0595cb893dc5da8bc8dd40672f0721df7a0f41c2a2994c149ee89fc2a375bc76c1f9b30ce2e5) (q (G 0x31b65687f9bea87fd1156d191f6871f8927779865a9e4441b471c) C C (u (D 0xa2a3b469) (u (D 17890) (u (q (u (q (q (F 0x63d9f411) (E 2009) (G 0x6ee8704b6) (q (F 0x223fb) (u (M 0x223a9695045bbbdb99718d9380cb5a8b) (u F (u (q (u (u (u (q (G 932) (G 932) (G 932) (q (P 0xe7236b6dc47ee6341fef11928a7d5d1d8bdb40cccf26773b4b058fae303f0204c086f4be62c13881e0756cb19c5f7d34d321dbaa976b088b17c1c4) G (R 0x1b4890176820cdb1ed47ab7c3084db440aa183d380a411701a879da77e9609daf05770992f29409950600b2f6f467efd88cf9a65cd399e8a928b67af0b030627ea0b7010f287c27d0bf770316276a0c2d0036c) (N 0x1ea47daa5320f305fdb7852ab434ceabac5dbc0618d01a0ab432b5e71df6f5f64adec2db30f15fa098ee896dfd26356))) (G 1941)) (G 2083)) (L 0x439f19892eafe5debe4675345f507ca581e)) F F (F 12910)) (K 0xa5ee293676cd8f52156f9981aa11fc2ee99a60153572cb)))) (E 1458) (E 1458))) (E 1828) (E 0x991eb) (G 0xbdfac9e13fe561418)) (D 2972)) D D (I 0x2dd0bf93718ccf05cac20ae62d3efe49e4a9c3546aa1b699e)) (E 0x2a6459b801118))))))) (F 0xc2d437793b38341f5cd4a5d76311ca23df4b4367)) (C 2293) (C 2293) (C 2293)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T12 : B 48 1599008245212156960752838753 :=
  (q (u (N 0x14a92d4c55005) (u (O 0x1e732e63a2fb2baaafb55ea2e967153) (u (N 0xd8be06c06e9555f) (q (u (M 0xca3b032d) (q (R 0x1b2a06b3159b5493010120f3f936ac99922c3139253882ffa463ec78a3600fb64fb0e6d447b74bfd892ba) (N 0x1cb9140296) (L 1408) (S 0x5b0830dadbb5e512ff4e1fd9ef2842468a133e77266299e3c23066b4077779540557dfe0aba1bc20f5ac0de6afa6af29aa36be2dbb85eae1c0679366512cabd82333b))) L L (u (R 0x1201961bb523f86f09b1c89f4b5ebf6f6a9c26e87fcf03a4007c7e1) (q (O 0x6d521cc0270f8d9b162) (L 1408) (u (L 2336) (u (q (R 0x108ad0e6dfc4c393aaab526c90d73ef4561ed9b6658a38cf59b50915809424b3e826a7471315086dfdabba368) M (O 0xaf3bdd89b19188) (S 0x7904fb698d1dadc08219ff2d2f2bee5ebec3e97b7b4e004992d9e20f8229203de0be496a71840472bef29ed2796848bce2cedba28a1769da58ce577cd033cb2a82beb7d8f336e05e)) (R 0x45052e28581d197eb51d395cede04925cfc9548026f4c7))) (O 0x1d6476a5be7926fd6e93725e52d413))))))) (P 0x17d5fa3fc25508903a8a5ae25fe187d5c42d4ac9d6f3cdd76ead633b475e94bf148bdcbb74ed371f1) (L 0x5a62c045) (P 0x620c93d4056e7e0cc3624ed865ee01d72b0743546dac764c6eb3b60e295f60fa0c8f80d4f93bec7690864da472d94c7fa07f610b3db56d7105ffed0f00f9b4f65e242fc0d3fd02e55765138355c2e3bc976b03402f3a5c22ff))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T13 : B 34 5956769903049457672 :=
  (q (q (G 1497) (u (u (u (u (u I (u (K 0x160b6e771) (u I (u (q J (q J J (u (q (q (K 1431) (K 1431) (u (M 0x4f0388b9a2e0d7) (u (M 0x768d548e14a1af) (u (M 0x33a10fdb89b982409) (q L L (u (R 0x311d82900bf78e7ff490231b779adea436571464bfdcbeeb0538234c76004807e96d70a3999a94ef1df57abcdddc97c54fc0cde83d3a423ce6724d212119871368444b67a50d27be23058454f) (R 0x214d51e7ebe5bdef9f2e768d72803e8b33df079b4162b031e332336a271a82282ea407e18197386a1c717fd7a6a76a5e7700e774c3705024d6f6d6a325dfd5c84e8f40d27ca3044fa844b294f5cc45c800dde3d00bbeff10d30e1b0300f8470b5612f5d71410be344a751)) L)))) (K 1431)) T12 (J 1491) (O 0x9dd6f265e43e87edb4b35daa05d94e9734b4)) J) J) J (J 1339)) (J 0xba626b6))))) H) (H 1798)) (H 2425)) H) G (G 1497)) (G 932) (q (I 0xd0f7b182) (G 1497) G (u H (u (M 0xb5f2ed0a7f63ad) (u (H 1798) (u H (u (u (S 0x92df16833f03d9683854fef7539d419fd832ecec7e3b0d027178022ef40ff8eec510737404469a3d04e) (u I (u (q J (q J J (u (q (R 0x5cf101d9d9e3aca783fa76f9f803d776f5261a1143507657a27176063842eccf5a31a9fe91280a89393d03f97ae9d4421b6227967ddd4f835d3d2d3046a4b325b215b08a463105679de5c7566f90d00f037cb990aa6bac1f368a336578f9c2477dd480fb1bc3a257a2621dd) (q (O 0x1d507ba1103478bb91abb61ef) (u (u (M 0x4dd6b809a0f6) (S 0x2b467d292c57803815126b3edfdfb8b2eb259a30996c8917196eab37e5f7f8394ea91f4c7adb6812833329eb533bfb192cc58a16c56693094103a9b912b234f2ca8ab2cc041e89d0d515e997c6ce3f38d737a717ab33dbc47d6b9cdcda7cc82d4494a133a9547e4d40fea436)) (K 4075)) (K 1431) (L 0x286f279)) (J 3920) (S 0xd5fae2723bf8c1be860ced5e78a00d145be732f8)) J) J) J (J 1339)) (J 0x1a8b742)))) I)))))) (M 0x1f71b135f2d9f48c912c9266e0cac24d94571686b4694eef52b0292))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T14 : B 56 104792604358223918626798411425988 :=
  (u (q (O 0x221948e) (u (q (S 0xbf6b2cd1b4d3980de2406c70080f25f6eaea8ab8cdbfc2a6d33aaf058d462f6bc24136cc196bb445f2d4e19269227af7d8a9e7ff490792a68cfd64d8e5f3a9e3b433d3a16a076f8204fd17609302) (u (u (S 0x1b7177755563a1d93662ef8fc54aa34fee4f674803) (u (S 0x7c59f3ea2a96b459bdc7dd96777e8f5329c0952a9a023f4bf456c0ebe45626da8696b09e6ec493479a) (u (S 0xa82653f4c2d67c52cfb6ad837497d42261093627965293bba7eaa0cdde3c497ae554127abe46010fbba70ae638b020f13588cb93cd8699ed0924154ff5364d6) (u (q (O 1822) O (O 1822) (q O (q (S 0x6c4b80931a1566543320327ac6add3ba9004ce0a67d6f8835210) (O 1341) (T 0x6bb049c4b81bd750214e39ea31da26b82f53d149e007cd6281862d814266ed767f5aec43ebfaf1091825743978668388cbc2a9eaf5fee0b73238) (S 0x152d9e4d086d1c5140)) O O)) (R 0x6861500bf7722e))))) N) M (M 0x31f93)) M) M (M 0x10f3405)) (T 0x5c65c122cee0ed5d206308c0b7fe2a75057ddbcbbefc32c4a845ecd0b8826d8a06ecaab462a7ecfdef147c0d4f7db5207750649c156b4))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T15 : B 48 1599008245212156961468481619 :=
  (q (u (S 0x4996867c31410638342f7db67a980cda32db356cc630e3a68114f69311bc7311d0c1f09b95ea341946716cb4796cd49a9bb798ff5028ded57a9381bcca6024a53eeb0c203cc698045) (S 0x226f83da350a71c039955ac6cf683f1c623fed87f7fe71e3c950c6eab067f33691877b8c1593ac45de1f6d5fb42f007db5838e888f21e22a09c3aff79ac5924071e3caaec3c1d0eaf00d9f970202876dcc7011aa4e36077a20cce4f86c229c34abdd611d08d460bd95256772c)) (K 1431) (u (K 12558) (u (K 2204) (u (q (R 0x6b91bdc30b2623e306379536aaa9cf21937fa617c22aae3fb0f01ed) L L (u (q (N 0x8efd002a2369) (u T14 (u (M 0x99ec5e4) (q (S 0xd8bf912850e47fb078af7d7ccb9c1978e1037d5e7e01b48bd8ccddf0d59114b27963962d08cb3e2aa783f927e0bfd32dbc5961e0e07e43e54a4df3a729cc144f670fe9f146766105a4de4eecd114a743f0) (O 0x3a3756227c036c) M (u M (q (N 0x8dde3651) (M 1892) M (u N (u (u (S 0xa8eaf96fc799c37c2cbedb3b6166e9c847b7d66e0645fb04ef) (S 0x91216f11d6f55394edd57c74bf00f8035e7619836830d4d020c6a0f8de0092ff452861050b36ac807980a0d9b7657ab2396b6e740d5695e7794b0a79ecdf229c2853f42459969ee281272bea72d1b6aacd57a2c5dce081ce)) (S 0x103613adb831e3b8799)))))))) (L 1408) (P 0x2840e785e55b2b087218e)) (S 0xba941301dfad680b7230ff9fc3bb8bd264dbbd6ff02b47507d35d7e4f54190576b97f879b14bf0afba87405e8cd97e743f78faedf850ecce95ea44bb54c8ec9c085fc61305121641878c7df0a264235dc72d523fa3c4f28a0dca316))) (K 3975)))) (S 0xa28c862f5db556514ea9691dbeeb94c292e7c971c4c5eab6c5830e6de2eb48a78d3676ad85853342678f21a02048c586910d597a31578a87ce32af95eb4ed37903912a6250528e4982d603c16b))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T16 : B 59 6706726678926330792115144121909282 :=
  (q (u N (u (N 2388) (u (u (u (O 2113) (q (O 1822) (q (q (O 3752) (O 1341) (q (u (q P P (u (u R (q (u (q (U 0x25df75711c92c7dfb3f8259103904bee3765cff6b08a) (S 29806) (q (U 0x219bf6befbd608e4adb1ad007b) (S 1498) (q (q S S (q (V 0x268233c68b08d16a119ffba157877d146073b1779e76aac18034b984a92c1248aadd59d4fe813d973d3b41f519080d09053) (T 0x1d5175) (U 0xa5fd7f9ccab36012218c) (V 0x16fa748417a209f0cb6b14059edb0151dcc513dabec6f7f79c1de88542540e820852e7)) S) (T 0x39ac6f38b459e318) S (T 0x4bb39f)) (S 0x9236e)) (T 0x1447372d42246)) (S 0xf6013f3)) (S 0xcbf3a0ce) (U 0x15e07eb4c6a26280b96cc08abf4f719009cbf6291ad) (T 0x29a79db840e57b6d03fe36f))) P) P) P) P (P 1785) P) (O 1341)) O O (R 0x3c6de149670)) O (O 1822))) (N 2415)) (N 2344)))) (u (u (N 2388) (u (u (u (S 0x7ba3dcdf1771688) (q (T 0x96ad12e8c3321e7719ee999e185ad3200442a75bb97f20ae9d264c8542) (S 0xee570fb540e096f609) (q O O (q (O 1341) (O 1341) (q (S 0x506f4d18c) (u (q P P (u (u R (q (T 0xe18e7350b17b2e7fa77607c8ed118d478) (R 1611) (V 0x1217ffb74dfa2b4767f9b8c0b694370e39d15a19930322ee26427848da85e75e022dbe1a64ff588421ddb9b48810d23476c59f6a9a17730f540dd371697dbf31e5835b9) (T 0xff81b841d30f))) P) P) P) (P 1785) (P 8856)) (O 1341)) O) (q (V 0x132566dc730c43e858ed3716b2c791d3c37a8b614f9195c8433bfe5d59d44b5ef609fc921644752453929e53be1eda79ff5780990293fce0d7bf1c6c1026191c5e1fa5a1) O O (T 0x38568dd34ac320f4b936509c3975c418f1f8a7a175313e62386fd480f69200f5077aaf600fb2c07af6502b)))) (N 0x37ef7)) (N 0x3ffa3))) N) M (M 3936))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T17 : B 55 26198151089555979656699781726208 :=
  (u (u (S 0x2d014211f4847ba46b1) (q (u M T16) (M 5556) M (u M (q (u N (u (N 2388) (u (u (u (O 2113) (q (O 33643) O (q (O 3585) O O (q (O 3752) (O 1341) (q (u (q P P (u (u R (q (U 0x2008f944495870f4b96913f24c962bb83a19d0008c38c6dcd9b49b7b44bfd363150f01b095bb619a05d685d8bb8cbe522c623bb540) (R 1611) (U 0x15897766918971504c3388a9ffda93f13f792ef922f5ad38b9e8f4c2e3214ccc7507fad7044bd383a962ec) (R 0x1201a9))) P) P) P) P (P 9725) P) (O 3752))) (q O (q (O 3752) (O 1341) (q (u (q (T 0xe9f5d72b91630698f3d7f4df235cfadbc595a5471d) P P (V 0x2520ff38a7706e9936bf5412d4856f3f3683c108c8617aa14c9d768259a02d3036d4ab6c7c57e1f6f9b93093534520fc645a1423b419a40037)) (S 0x61b91425d70508)) (T 0x7d4c10d7035b3cae5134) (P 0x29009) (T 0x1344a31a1d0294bea347e0437fe20f60c92b936232219d924056f67ec355d3b7c59b1bedee2a908eeb5933b347383609)) (R 0x279d912b)) O O))) (N 2415)) (N 2344)))) (O 0xad954215) M (M 3936))))) (T 0x26ba1b996293bea81db198b3fe721dcd92c9c0d9b67a819b5371ab11dd7482f57192a92de21086a4))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T18 : B 62 429230507451285170695369223803021584 :=
  (u (u (u (T 0xda4f1c22917a27e3198a3d76aee82b5a5c67a9729) (q (S 0x2e1e9656af9f4cc) O (q (q (O 1341) (S 0x1694539ef05103e5) (O 1341) (q (S 0xa53d226d239261560ea1293fbc7d18b34bd) (P 1785) (T 0x21a3a13a142ded5c28d97a3e010d328cdefd65bbe156cf7cff32d5e767372239724fffcd1481213f5694bfe67b014bcff457a3a5) (u (q P P (u (u R (q (S 0x8cd234e) (V 0x116ce24b1dd796bc837dffd85cc06603cac2bfa2f43c574a402d9249f09b4ba3e9c9045430fac32db26e6c56d788bc4bcac087b5d2dfe19b7c0347c0701832c2f06f3d77a9478) (R 3885) (U 0x7e19965e087ae5dfc1f88e6198072c1bec5f4a7e4a7497bc2c36e05f024eb5ad))) P) P) P))) O O (S 0x1fe3446e7f79c1ffcd13d137c3)) (W 0x48b6d85d0d39029c506d11096b31614318007e567aaa3bb0ee842e2b64f836c00081ed3b3d7e1beb3ea47b7b9f9ff76cacc79ade82b6714ae7554065da))) (N 0x37ef7)) (u (u (P 0xaa752f) (q (O 1822) O (P 0x4bb834b) (q O (q (T 0x4492dbd308bf6930e84fda5acf8708e929086ab1a78f8853cab5beb12f3daf5a5f3e4bface5c9fbdf984a473e9401a58575fa6c5e0d1c3) (R 0x3aae235) (O 0x20e11) (V 0x39f2806dace9e3d2a3ee1a747dae4426836dfa1b59b4c32f763649a00711303961eadbe22425756510ee16e74d99575c36566b2d51431e18fa264917a8dd7ffdc9181be3cc1ca)) O O))) (U 0x715b034b0fb73cd914954ca2cce5c68984e04baf4cfe9a948c5134152d17dfd6f5b050326b5c46b23141fc8dcb4600c8dd263b312)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T19 : B 67 439532039630116014792058085184895068196 :=
  (q (T 0x357af526e63ead1eb2729f38768206477a963c09fb48375a5a5e870e85c350945ef46798000f) (O 1341) (q (T 0x26cfbd8b0ef1b2a2741c463a1bda43a40465dd7a6cae330c636dff88588acb7528b69aff70ab491b4aa1e1fa0cf57e75d49cc9b22e962f7f05af8b9548ff9331ec2c3c1) (U 0x43c04d09be41cfe5b3629a0f2b97a07b2a54f150e) (R 0x48f79549) (u (T 0x4c9faccca5586b8145079fabf013fa) (T 0x81947244d30217d56809330146c5593377d803d2c67c1fce5ae2cfac1d8a9e8ef486c316e1fa6e576a4f9f6ff6fa39ce729d61f120f9c6bf3c7f4efeef2e7ff84c8b16fce7a71fe738))) (q (P 1785) (u (S 0x5b5ed5ad4ab08f86717890057583) (q P P (u (u (q (T 0x3696f66281fa81fca59150c) (R 0x2466fc4289) (T 0x3fd6191e355d3946afc393f32b6612bd) (T 0x4329e551d59863ab27e93b5764bec119cc31ba1b53f943056a10cd15aabbd6257120f83d800a31ec4fc9cde52c186505bcba774b7aa01ba34ccfe4e2592b3fa)) R) (S 0xb2df4a1f892e5870d1a1d6)) P)) (P 1785) (P 0x46fcf)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T20 : B 57 419170417432895674507196507630248 :=
  (q (u M (q (u N (u (N 2388) (u (u (u (O 2113) (q (O 0x23e83) (q T19 O O (S 0x1b2d7675a0885d6f77af9da8e7a0492d1d828)) O (O 3800))) (S 0x6709f370b8c3d202d5729253)) (O 0xbae976a2)))) (u (u (N 2388) (u (u (u (q (T 0x320f73b1caa00e21db3eaf86240b2e39d319840798383f85506a582b15cafaaf596b33a2f0a8824275f8beba571b25a41e7ce915f3d9f95fad1baa20628abb8fdfd79c8012b0bab04e) (q O (q (S 0x1e7f8b2f471102b67d296eaa831b8edde093) (O 1341) (T 0x47ccdc978afb93cbde868cf3f9c7718859e595c07aa6035090a7fa11856d0fe888d66d1df25a57380075b9f634022) (T 0x5ef5f7b1c1368f088ffed0c2139d21b8a19ae8c19aabfa63af722b357)) O O) (O 3800) (T 0x5e560e45a06fdc4e3cc296ea31f07b13a0b30ce775b62b2e760da8205c28857fcb1eb176b98f313bbd30efaa49f0a7361323df8ffb4fa6681d2a0799b0e34a3)) (P 0xcc323cf218325)) (P 0x170236414a916e123)) (O 0x270fbf0f613ab))) N) M (M 1892))) (M 5556) M (u M (q (u N (u (N 2388) (u (u (u (q (S 0x36ca171ecebc6e260268) O (O 3800) (q O (q (R 0xa296f191d4) (O 1341) (q (T 0x4a452f906b3c26b1289f45d8cef305b0adfea5caf02761061bfde8dfe5d27d479d55a662c9) (T 0xc679a1413f6be697e1c9ebc09b532b46e547b31962cc2607994fbdfe8ba9f6ac9b4d016a5ef78f00a9cb6d919830fca50167ed512c) (P 13703) (S 0x1e1a15b9d159298ba0502b14a9d4bf5b6a88208955ac)) (O 1341)) O O)) (S 0x317bea0f4cdcdbf89d3435a492cf7e82100)) (P 0x13cedf6d52490da)) (O 0x6b752c)))) (O 0x318427) M (M 1892))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T21 : B 54 6549537772388994914174945434252 :=
  (q (u (u (q (N 0x2400638) (M 5556) M (u M (q M M (u (u (N 2388) (u (u (u (q (T 0x80cec5bfb2ac10536e6c2c92263701db348e1c6ebab13d3874fcb9fdb5fffe279e8b89790dcef5a663a1c2775c377a5d7c8aac560ccc803e516d4eb25f1a1) (U 0x2ce4f38a6a51aca122020ee309c40091e4daa77fe2ce86cbc24168e704ff50bf00f69faef537b8dc334d02100) (O 1822) (S 0x48d58464d890889da8c2e3964c1753cb)) (O 0x3b1c3)) (P 0x4fc9f28a5)) (O 0x5dd17c))) N) M))) (M 2215)) (T 0xb2c655f1d0f6a79c83826c83a4aa7885788fff1e4927a4283b59d07585136333d749adc5c0e961094224b8c92ece4824a95745e14b4aa5eeee38ec30730b0)) (u (u (R 0x2bf953aeb04af162a707c847e21c36b8d6bb47a7df) (q (U 0x30faa277b2983d68d3d8c9c206eaac55e6f249b1528e17caacb12382def056562aba8a76ba83b67d1ffc97314ff7caa7bc99ff6b0636f13515cdce652ef0fb669a575fda2ff76ac5e06733942265) (M 5556) M (u M (q (O 0x8add5c92f6525c7) (M 3936) M (u N (u (U 0x3a4702d9e30a5ba481d241fc50da2218ab47663cebc2e3d615e82821be751773817a509ac480b4d968a491a931b095caf893a76222d27f9bf3ce7342beef9a8c31ed41ca03e9a2f173c444a1a06e8bb) (P 0x6b767ea696f2d076663))))))) (L 2336)) (L 1408) (P 0xdf4f1e91416de43e57812847418c))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T22 : B 48 1599008245212156961468492537 :=
  (q (u (u (u (q (u (q T17 (L 1408) (L 4039) (M 0x64d0ff)) (L 0x20ecc)) L L (u (q (L 1408) (L 1408) (u (M 0x79a709141) (u (M 2215) (q (M 2251) (u (q (u N (u (u (u (u (O 2113) (q (O 1822) (q O (q (O 1341) (q (P 1785) P (u (q P P (u (u R (q (T 0x1e98b630060160) (V 0x1552c11b21ae840bb23ed05d0f9edb7574f178bc72889480011a5e67972ccd3758e) (R 0x2beab) (U 0x887980caeccdb8220da8f6f580b46af1498a418ab188fd47568c1dc01ca03f53264f623c667df91410cca00471fff2b8d853a6c29d0b7edfd2794b9cd2d3a57bc8448f))) P) P) P) P) (O 1341) (O 3752)) O O) (O 1822) (O 1822))) (N 2415)) (N 0x3fff3)) (N 12542))) (u (u T18 (S 0xb870c16685ab79d2d667b)) N) M (M 1892)) M) M (M 0x534d7)))) (L 1408)) (L 2161))) (K 2304)) (u (P 0x3e023f07432668dfd4871) (q L L (u (R 0xb4fec2526a41f48a5a2d0b35eacce1c37b3982ca17ce2ebaeec478e4f861cc0108) (q (L 1408) (L 1408) (u (L 2336) (u T20 (M 2215))) (L 1408))) L))) (O 0x1361dbab520ff84f141cbcf47896903559)) (K 1431) (u (K 0x9f46f7fd) (u (K 2204) (u (q (P 0x176df5a1a7ce3835245a1bb328ecda0fa841ddfdb45d109820f) L L (u T21 (S 0xdd53940e093fa6d46029d73d0b4b794c66c57f4a5fa5d7054b6aab2167c634d36d5fc5e4e9755f5be09055652bf1809b8fe47ca1288b84ad1724d57234b))) (M 0x17a90c068)))) (u (u (K 2204) (u (q (u (q (u (u (q M (u M (q (u N (u (u (T 0xddf7b09e5e0662c0a9abe87e11e6695a1f43f5009c2ae7951ff96bda4e6c69aa4e97708bc89e5982098971276e10f2b2b93692099a8626126f5) (T 0x8427a33ad9113e068c7920b9f473ec3f1d52de950353ced6fcf585fca05b83242452ff144c6bd4bc3dd3da886d2303010c60c875225bb092e9f647)) (O 0x1e7261))) (O 0x26d862c937a) M (R 0x444c5f882ae8f9c776cc))) M M) (M 2215)) (M 12474)) (L 1408) (L 0x48f68) (S 0x10329065357c70be2f41faf37c60748d4f2009d38378c3ba887ec38a1930169cf09c3111a)) (L 3759)) L L (S 0x89ed22f831f883d4ecb8361e2a870d180497ffb554256416492e7516e893fd1edaadb3dc7bcd0ccb0e89d6dcdbbac4d2f4e491df48d02186d0044f9c63e3cdc2661112daeccea41b274849150c410dbf0f5e1d8e93ae)) (N 0x400d01d943fd340))) (K 2220)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T23 : B 41 97595718091562314542754 :=
  (u (u (u (q (M 0xf8237ebc6a4b72a93c74960f8ceb3a4fe38bede92ce6724b9ad9ca2a43e3171) (q (J 1984) (u (q (q (K 0x67f9b) (K 1431) (u (R 0xaee7c08c9e8794693e674150e3ee968431beee4f70bc9dceb3d1ebd7f81f8aa886ed01838fbe1a0006e16626e2f346fd3233ed7431458) (U 0xe5c30d045776be6d3b77b14f9fe12307f524880facbbf6dba0182182d1fb3d762f05ca7d36a281e5d6af2e39a8d886bb41d0c1f6545e066cad89ea4ab0c5a9ae247df132b60c)) (K 8044)) (T 0x1e5cb9b821753ff0031c768fb8d3b3de8aa3e78068c64f63c5e9953159c3fe4338c7e798065b15dcf6bbfe52d9e7d4c5a626c7a3268fb44179c61884d8de6046f85e624f73252) (N 0x14312327b422e9f159) T15) J) J (J 1984)) (J 1339) (S 0x139bbe1ef482afd7f919142ce48c83d73868cc90cebdabea8174d90166d1bae6cf91ba9c0174b511c4e4b49acbefbfae57913aa7e853f9b1a3eda657964667b70dae9233763ff61156d2c7fc219053336eb7a80785d5aab0ccbd8c58654383ab3ca2689e58c80185ee609bde5768be7f4de38f3d4ee005ab80b5b48d71e5e7c10b)) (L 0x51f878ec3f35e3aa863ca7aa1c25fcf4cbb3aeec7ee692b)) I) (u I (u (K 0x370ed826929) (q (O 0x15e8d388612eefff6d0387769444f7a1eef34f9cbccf26a0d6) (J 1339) (J 1339) (q (N 0x55b95ee5263c96914e) (u (q (J 1491) (q (u (u (u (K 2304) (q L L (u (q (L 1408) (L 1408) (u (u (q M M (u (q (S 0x442d914f660e8f91e044c10384ce636482aa85ca945d69b0d0051be9765c548a1c18a15243ae7c034777a60e26e496bc) (S 0xd42a3547d840c021702f42f53b852dfe78ae312856d0bb20574d437928e8eb7ad180d0b37669502ac78f20410) M (M 3936)) M) M) (M 2215)) (O 0x82b5814f9d77a01b957b)) (L 1408)) (L 2161)) L)) (K 2204)) (K 2220)) (K 1431) (N 0x829aacb67326305d) (M 0x1121584a44c)) (J 1491) (J 1491)) J) J (u J (q (M 0x12513de77c70fd) T22 (J 1491) (J 0x2ff53))))))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T24 : B 65 27470752476882452313762101339175266856 :=
  (q (q (T 0x4ab100c125a3adfdcba6b57f0e021433a088b03e7bb8f5537852517ce620b80e45040d433eb1070f0362e) O O (q (q (R 0x3116419b37a4202) (P 1785) (u (S 0x10ff10b5cc) (q (u (R 0x1d846343) (u R (q (u (q (V 0xf3e5aa68f3a837177597a424e580c4da6d8e6206b851a) (R 1557) (V 0x887cdfc8a63736bfc94bdc7648e803de9c0415c5d1c8e42c02366566f938b856a0e53242ee8fde91dbca02ed33bf) (T 0x82f51a8fb01095)) (T 0x160c3b81a9195dfc2c2fab26769a)) (R 1611) (U 0xa99faf48782c3ac105843040aa7b4985281f1a85d5f37085cac08b4ca684d542d98882a886c445cdeb01968c5887bc81dcfa6d816692a1) (T 0xf13fea70ff)))) P P (P 3918))) (T 0x992dcfbb53008fcc0f6127a19dc87ec1c9379)) (U 0x3300b3220d0ffab46c1736ddee223c5009af4d40c) (O 3752) (S 0x3df7425a9b93c7480f9))) (T 0x3e2d594198cbbbaac3c1b9739119c48fd2ed0057272e9b0d66479e7696651a2df49c811c97d1b0d486567bb41c8) (T 0x5ef287d52aa5f94514bab0477d9b142107c) (q (S 0x8d1a18340a8f1a2d6be0fb585d3c86b6921bb52975d858f955e357c1adcf438d0d93787) O O (T 0xe638d391bb8055b6703a408e34095f0719393478d86324a95e300522e18223f954a5f86fb22155369a17548de5328830)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T25 : B 57 419170417432898747463410970141224 :=
  (q (u M (q (M 0x31fb3) M (u N (u (u (u (R 0x52075d27568079e1f23c142) (u (q (q (q (R 0x10c9ed0c2) (q (S 0x12ee9b1c81669) (P 1785) (U 0x955e84e119f434c45885163db690935926dc7b4a1bc7971db0cf769adbace9c54be8b856cc62552f2573af151de1b19ac763095435009d46b1f1052) (S 0xffa2201b6bcf660)) (O 1341) (q (P 4034) (P 1785) (u (q P (u (u (q (U 0x874d3af7b5607e75213f32542dbfd6aaa125a97216efdb0515423c663b017ab968282344a) (U 0x64a69f221c40a170e34b280b9ba58a5376f92c6f077204728984a1b1b7c13b4e39c) (R 0x2beab) (T 0x2ab91c1592efc0e3e36ab49d811f)) R) (S 0x1b74e7862de2952)) P P) (U 0x1ad8783a7c12d7ea3a43644bba0a04d6dd3611aed4c517758516666da21d478b541b2502a)) (P 0x47f33))) O O (S 0xb840d2c2198e4532038e59d08cb06f347885831c)) (O 0x29b3394) (P 0x3f5b0130) (P 0x503ee29e)) (O 2113))) (u (O 0x1d75ec) (u T24 (P 0x9d07a1)))) (S 0x438600bbbdd5d531364bca095f3bb09282f6e44f4447cd9384804))) (O 0x5adc66351718f))) (M 2251) M (M 0x2f7af))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T26 : B 63 1716922029805153269610131334203352138 :=
  (u (u (O 0x1f4767) (q (O 1822) O (O 0x5b01460) (q O (q (S 0x28b0e00c1951b67deaa22a0) (q (R 0x227d6c82247e) (u (U 0xd323da66b8948af1f2cf0301fe9f0108c45190606b0bb60c99d05635ff07a69c5215b8c35a00c52364fd0e88542bfa6f76c) (q P P (u (S 0x153be2c04af) (u R (q (S 0x822f82d1d94f083) (R 0x6a617339c) (R 16899) (u (R 2066) (q (T 0xb47389ddf5fbb289) (q (V 0xaa08316e817b3eb) (V 0x28999d0f885a5788cb77e2df57d8d912d24dbb374e20e7d2c0722822d7c57845715cb2382b975b4e56d971816430e780ee2129455a53cf68c082c3b76c6c02ec98539f66a8247d) (S 1498) (T 0x994b854fad1af)) (R 1557) (T 0x7ef8796de1079026)))))) P)) (P 1785) (T 0x85326965487fa12ab2fa513fb7e894b0769e0efe2a6fbbbc0119214145e647)) (O 1341) (T 0x1ee49fafdbb910e2eb784209bd754dd418)) O O))) (u (O 2113) (q (O 1822) O (O 1822) (q O (q (q (P 1785) P (u (q P P (u (u R (q (U 0x2901b79b99d393a9bdd4b6e6fab518a) (T 0xeeba8d62b458ab9d17115) (S 0xb8d6bd1fe) (u (U 0x7336d6f76b6977de383779547a3b540878d16b) (V 0x9b82d57b33d9eaba2e6d4d935a1304f644bf8346da7bd1c5848ee22bfb5ff613f9d7a7f4af8858f9f43f9171ee998de95c7c99bb56d16936fdd8b28f5f2fb719d4e380ca)))) P) P) P) P) (U 0x20b81ff32d05a31ff9b8b63a7ef2ec90d494b92ef4237ad66332982b3d4b42451713dd7b24d0be257c0df213) (O 0x1ffe7) (q (T 0x62fad3d7c6aced416ba84ca60126fe33f7d960d0cb1b9870d82e91011c92bea741c4c3baf32ee4d36cc7687ac85913379a6a368823c4) P (T 0x1cba5542737e57b482f31c8d6a37eed668ec5d4a6af16c2951553ce41b7) P)) O O))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T27 : B 65 27470752476882452313762101358526342144 :=
  (q (T 0xb051be30bee85594a97f3debe4ac8d1989f0fc6dd1432) (q (q (T 0x1048a245a714b30624207f8868824d591dbf2f967edc1504a6217bae55c0a6fd8d458f374e95493854e88d0bd19db92bb92c52908c539e78b84c8be9430e1) (O 3752) (T 0x121f54cfa5c84c2bdba42c612eeff0464e32a52f1bdbc5786cad6d7b400f40ce) (S 0x98f59e3a26fda56d42b8a70a7cb9cd760dd58facacc59edc1be392)) O O (T 0x6970b1b74f481f12c9424bb1d948d26f1db743fdbd597ef2245476a264b56f22c13e25648956460095)) O (q O O (q (S 0x85f314ea72ddddde3a31b) (O 1341) (q (T 0xc80dcd6433ed3dcdf0ddd2a3b956ee36220e120657eb548d2fc456be595429b) (U 0xe38ad425248db0ba7654f6) (P 1785) (u (T 0x8a987199fc6c8b290) (q (u P (u (q (U 0x3c0753c25ab7e5a336c1d9856a9e8aeb3712423162582e045887e257a8b5d609869b0814aa101b6e662f304b39218a54d1ca99621fa1880f91f80a8f13ab206f) (R 0x4de6401) (T 0x1c51531b6d2a1ca2922082ccf5b7) (T 0x31bd442b2587efc134ba0f422118f)) R)) P P (u (U 0x20a56ec9fa85c2fe2330a258c328435edcaa7bbeb73394db9b706519c293b1329017ed66f0aa4369324f) (V 0x74faac85033a437c00c3c4a5c397dacc9e939ff33aa2c5b20e1a83b94889bf0d8584a4c3c3931c43380def4f9aad33a))))) (T 0x1dd6c5e131023b723041db)) O))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T28 : B 61 107307626862822079350633208431743524 :=
  (u (u (u (u T27 (O 0x26e57)) (T 0xa074a1264b90489ddce699b5a958aeec4197863c9393ea6715ff74008d9ab4ed83a1cdc261)) (T 0x2331b1aa00e2b7a47201b1d4aab96537983983d2c8c9c358237ad9ffa2b77c9e7c594fff23e874c99b2950b0edb87256ddb35be381)) (u (S 0x1928f306dfaf717cd7c0cc3af8489098601fd3909f) (u (O 0x11d48c) (u (R 0xa0a285ea7b1501) (q (O 3800) (O 3800) O (q O O (q (q (S 0x10ea6e37ab45e) (P 4034) (T 0x32c8339414611a47e2e2f9b3817b55aaa3348c332) (u (V 0x7181486f590d9e6ccdfada06b9ee91b62e855ad3f251c93c7be7f6eeb2873568bfce491183b7c0e7def76a3594e62ded0d7df630fc6e24d55ccfe07dbc70e4b75e0a7702bdcc0b675ea) (S 0x2bfc5b0aba09f79c))) (q (R 0x168f94ca4227) (u (q P (u P (u (q (u (R 3761) (q (V 0x68e08da0659f54b8c688f1dfeae3d482947def1739524a7196352b3b67d0f0cfba46eeacd56f76c9bea4287f92ca) (R 1557) (T 0x11b047c490eaa80752f9) (W 0x108265ede43c8be75feece6d62e41e0937f9df85b2acb96b0f0f3837f4a492ed269f62dae9be45a51415))) (R 0x64315a) (R 0xe145c) (S 0x41b1e4dc32d13898006)) R)) P P) (U 0x3c4682c4db60382f4be4b71925472fa476e9)) (P 1785) (S 0x6e1504d5652d8)) (O 3752) (R 0xa8122bbc6a217)) O))))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T29 : B 59 6706726678926379959414575526983970 :=
  (q (u N (u (u (u (u (O 2113) (q O (q O O (q (q (P 4034) (P 1785) (V 0x1ab68ab088c7c9fc345363f3a3baf2df067fff4067f71020c181408677559ab7b1a5eeb0189d4576d104eadfc457cb11d9748163f02836c) (T 0xbec9863e12327cf002641ca03e264096dbedd2041c95eff24f)) (O 3752) (U 0xb171a856b71999d2d5620263c315deed76950b376) (S 0xb0c70c1f3471ad7d278d4c13679de9e4339)) O) O O)) (O 75550)) (O 0x12e125765)) (O 0x1ab201))) (u T28 N) M (u N (u (O 0x167cb54fd7cd) (u (P 0x8966d1bbaf44b5985f) (u (O 10133) (u (O 2113) (q (O 3800) (q (q (q (P 4557) (T 0x1567b49f61dd056af78e256d32a4f3282401df5541d6b64d9302064af55f765e) (P 1785) (U 0x2b151ef22f6448dacaac6bde2c5b034a185323cfbd047e044a4db301a5fe67ec6cd0d793b35fc3ad11bf1535c353c7ba38d791d0c94a51574)) (T 0x11df6f10dabfc5f76af1323ef277a637ebf42fb9205558c786c083) (P 0x120302) (q (P 1785) (u (P 2118) (q (U 0x157804fa7f932d7822811813323ea58fd19aa4b337e83fa6c7c3e1562e08c88e0b9bd0d3b3e6166e83d08a2c24b80d63350ba635f974723315c) P P (T 0xa1ff7b81765079f0a4273e4906b4dce81c58b497160a9c))) (P 1785) (P 0x46fdb))) O O (T 0x18b09bfed81074a9da79e78eaa220ff07429de796f7cf7270c7290d7dfca531769b78ff72ca33ee)) O (O 0x23ecb))))))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T30 : B 62 429230507451288317402532833726974906 :=
  (u (u (u (q (T 0x4361e3d2d3eec27179d1b7f1192b6d7abac75e96c93106a10b4916fadd3d519012b) O (S 0x98d4f0407610ff4f7ab8d30071) (q O (q (R 0x5fb45f) (q P (T 0xabe92044f650f2074c0b0d5a72c6dbb52cc50ba64e3055) P (W 0x18bf8701da2e9b6c491e9804c6bd6a726160e609884ab8cf9717ddb189e54618af960b9d3c13dabb454302f76267c8a95c322cae2d1ec823b8d2aa5732c13550a171e15d9f8e9c117)) (O 1341) (T 0x19fce8f27849a5e235323138ee43616d578d43dcdbf2ad68f126531c0fd5f69aa53c396e9629f)) O O)) (O 2113)) (S 0xab4dde9ce6008f36d7458c22b171c4012231fbffcf50017393)) (u (S 0x2e1b157f8987bbe063) (u (T 0x207ee743948f0cc74ef0c837ffeadf5642d1c8dd3afbdf4154e74f4a027de20af371dfb7ca5c90a34cfcc294a36577b409994b3b61a4dc4c1adea673dfab71096cb932aa2c075d634b0977ff1cdf2c811d) (q (O 0x23eeb) O (U 0x7c0392fc71f65128288a3579765b23a1d6027224d6ea4f77330c5721c332236c986709bb010d9c1ed) (q O (q (R 0x2abfc78b3a8) (P 0x21634a) (P 78420) (q P (u P (q P (u (S 0x1ad878d750) (u R (q (U 0x64b545437d3a75e77793b765c332ed67ce71e44112eef94eed0100fbef17f9f4943de344cff0f9926ec5111f67bbadca92d237de13fa6dd04f808acc1a078719c5317c18f68719b) (R 1611) (U 0x39323e85c5aa2c7d683b09d3db5c21a460b59fc83093f72f6a8eb0a7c009c28352) (T 0x91ac11d798fbf3d8248)))) P P)) P (P 0x40a27c))) O O)))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T31 : B 59 6706726678926379959414575526983982 :=
  (q (u N (u (u (u (u (q (R 0x7b279d3fd35aa5f24d) (T 0xc818b29df6cc336347c796cb3a2796939ea2be767623dd7db35c2ec9a87d2acdd360b0fd0355e3e3db662) (O 1822) (q (S 0x552d48a9eb25aef20b1a0f8d84a512ce70c78d5eff15cdef89932584b8a35babfb774e7896060390) O O (q (S 0x492d2108775343df02d646f) (O 1341) (q (T 0x195da15c4bc463d4aa) (P 1785) (u (S 0x7ae2714fcabccf6f89293475a) (q (U 0x87187423127b719ebb65c622032993367cb2ee71b58990f91d51af8d96d90d31f22e783415a00306df21d94192ae6e160ac3e1f3f939d671fdaf9c697536a6866e) P P (U 0x411282ffa5c7ff6413e8e5b5b53088e21337f7a3969640fe68250cbf687a7e))) (S 0x930603234b83c35286e061)) (R 0x1b19603e)))) (S 0x31141a46f0a82a93511119)) (S 0x49b10185bff0713f73f537)) (T 0x23f8a3ca71fad0892681332dc4bce67ba383968f82bb246b5)) (T 0x1c849dd3a06514d897c4529b1acd07b47f853ef4b38c33cbf1294352e1e923ce))) (P 0x6b0bed912e92366b7918613ce) M (u N (u (T 0x2ad912015e2d16366e66f64649af2ed64022) T30)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T32 : B 54 6549537772389042929115796413070 :=
  (q (u (N 0x27a599a74ff) (u (q (R 0x1da563d64dc101ba03a134) (T 0xedacbfa4a3b86ca51729377b1889a0934ad1d98043d527f9ecd8b521614ab) M (T 0x23a9357544b3a3a4650c10036a9157f34fdb2a913f004e7b3c266a0f1901631b109d14790b5f6198556baf295d21d25af6164e2d3397b6a826e0e70395251eda8f75797158aaf0cfc6b6011bd389a9a525da)) (T 0x810c0d5a644e06989d853cac4c903b0a9878317320e5530c2c65a3fdf26ccf6dbbe3cab7452b04603e6da8118811c3eec1a1523b86f989672))) (u (u (q (M 0xfcfea) (u (q (u N (u (u (N 4008) (u (U 0x632a109dc1b1075e71a1937e7b64d1084cbbf0d40faa134d2dfc4eb4ee5c84c5f45d37491b87fecf504984096712542ff06349ba26c72579d720c323fbb3eea093a73ca6847087d3e71d65f347dc) (T 0x37451e60d21fc5e51036744d))) (N 2388))) (u (u (u (O 0x1e949b50c) (u (u (q (O 33643) O (O 0x199d269) (q O (q (S 0x43aa5d28043aabcc84969b96a2238) (U 0x5ea2766b8e6e21025c19e6fb16171e7b64bf3cebda082e81be6411d59ead8e1e7a973c2cd89900a8fb344d50bdec5dbd61ba4b06fa1d969db9d298f8a02b) (O 1341) (T 0x7982ad87e4a9da3191ff5e674f9043face875b38b2203147c92d7464ae6e812363)) O O)) (O 0x39e159)) (S 0x1d0b1e5ba723156c3125b585b2357e949bc29ef366f073d42205f0dcb582241711d21c704edb957005f16e))) (N 4037)) N) M (O 0x450e3fec450b)) M) M (M 5556)) (q (u M T29) (N 0x16c8d34e3b7) M (u M T31))) (M 0xbe75a)) (L 1408) (u (W 0xa1d170821b4f1a9163e34aa9b50f2de645588768bbccab67411717209fa805f7190) (u (M 2215) (q (M 5193) (M 5193) M (u M (q M M (u (u (u (O 0x241f723) (u (u (O 0x26e57) (q (O 75336) (V 0xdd3e6af87003e55fef72045069569ee8aedf2ee8dcdaa4438b744b90e8e1b1b9d2e46eb24915997d819447d4d9d0435aa601356fb3a7f388a783a87a3ab756530d7b43532a51ff2af) (O 1822) (S 0x10bab9ee4f893620c9b246a6ec4d45dee47688b745d6cc711ff99ef6657))) (S 0x158b8f6a1b4771e85f4436692b3d8))) (N 0x47fcb)) N) M))))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T33 : B 62 429230507451288317402532833760414114 :=
  (u (u (S 0x4832359fc80684b9) (u (q (q O (q (P 0x2e8407e) (O 1341) (q (u (R 0x1ee08dee675d) (q (u (T 0xf0b4bdce670f95b) (u R (q (T 0x4c27b7e89655072d223be459) (R 1611) (U 0x99e359c44c73cf8caa1aac1c07d1f21f9db1e60d4cab59af5a7de442a5496759ea86b1adb792170a2025f970fbd87d9852b0e0) (T 0x20f50deda87535326204b5)))) P P (S 0x26cd66d25f787e4785160aa4df662f))) (u (q (u (T 0x71a0242b3a69e7161d) (u R (q (T 0x887906fa725d5111a00196084967c842e80b7b022e) (T 0x4d26d721e5540cca2b52d521) (R 3885) (T 0x5fc4d7de43c338207bc4eabe80ef8f05ab4b2d015ad25afec976385ab042de1b70734c89363512c17033effe3ce37dc4b078)))) P P (S 0x74bbf6f95270965f26cb70a55)) (P 3978)) (P 13703) (T 0x2ec8a987dd346a76166bc173e26d50581d424553d81fd90b5e6dfb2ac4bc)) (P 0x22b0ee)) O O) O (S 0x2291ef18f687d2268ef1bffd78e0d9) (S 0x5e8a679e85e29799c00d069a)) (R 0x1a272081f8d00a9453f))) (N 4008))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T34 : B 64 6867688119220613078440525340166756874 :=
  (u (q (P 0x1a6cf664) O (S 0x122e418ac4d0f3d557a2749bc5d02710b2135c) (q O (q (S 0x3af78d8d184969cd9e2acc4b28b104f4b55c03e53c8c0685216223c) (U 0x2952c703ac21ec27412c1930f) (S 0xb8839b90015b461af72726bde3bb0ad) (q (u (q P P P (u P (u (q (T 0x3622b3b24c6d03662388) (u (S 0x48200ad) (q (q (V 0x52783cdf83f4693df2c33f971552f49c3f265f39db8157ece72c4afb9089f5512a378c2b39642d7f4560d3397d5c7607fd155) (T 0xc21503dea45a247883d3) (S 1498) (U 0x152bb800eef6ae24c52fa7fc0b6d4583c6)) (T 0x8639f46d557b) (U 0x3bb8385b459f87794433287d83b5eaa10b43c25d281bb404a6) (U 0x1186c52e273e2b2130ba6e8f688798744d03cf))) (R 1611) (T 0xe482dc4932b975d4ba057155b10a1660f2008f1b876602bbc1c04fc5882bd6f212944e464bb67512c)) R))) (P 2118)) (P 1785) (R 0xdfacb0c41f) (P 4557))) O O)) (U 0x1d9c453d67f841e31122f796f3eb8726b5b812b8a139513e68c3be610c9c1424d09d))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T35 : B 48 1599008245212168683866161233 :=
  (q (u (u (u (q (R 0x40781210c5201aceba9ee77f7cb80adaab72cc125c2ea4feaee2517d) L L (u (O 0xc03aba47fc27314a) (q (L 1408) (L 1408) (u (L 4054) (u (M 2215) (q (M 2251) (u (q (P 0x36f1ea5ab4f0c7) (u (u (u (R 0x10f2883ba78f788a18d6e2cb) (U 0x1ecbea6f2b3d096c75f62a37eaf0bcfb3d2d8c53ac007e86e8ba514dffb644d0b020f4aea04869991a40ecbf0a0fe17cd797e14f232e87e9b3e693954471ebe44e52ddcac8dc176094550b)) (u (O 0x51441462) T26)) N) M (M 1892)) M) M (M 5556)))) (L 1408)))) (K 2304)) (u (S 0x5fc2d774ffd1262c346146d3a5d6103dcad4e01f035ed30441f299f9c14b426fd4d57bdc6da5431aaa91d820277e15e5d1) (S 0x353f63f22c8860ba866f175bcfe1ca4fd54eaca22a7a0f19d97c9a6cf80d1cc732d0d5e8f81338cdb39ec1115988186e8fccebb56218b1d1a1da62ac749498fe9a5e55125))) (S 0x15477abc08507d7e01c1dfef358158c9bfca548e44b0cb03039dff3470ebf484a722225a31897585b865a4c15765be3c5953fe0085584e4d302bd199dc329b601151e0bc3169)) (K 1431) (u (K 0x84e571) (u (K 2204) (u (q (u (L 2161) (q (L 1408) (u (u (q (O 0x2a764fb3b4) (M 5556) M (u M (q M M (u (u (N 0x47fbf) (u (N 2344) (u (u (O 2113) (q (O 1822) O (O 3800) (q O (q (T 0xdfbbfc9f1a28083d41e54ad65e6bac9b770a6) (O 3752) (T 0xd295ef687af62ae5a1f330) (q (u (T 0x2f1bd759003193e2c0eceb24cb76739d68336b3435d31810a9524199ccb827db230c7879b4ee1d2fbd1b5b9c826f923bf49b310339e1f68559d6e857894628609b0ea0c989e3024a) (S 0x38d6b7bb406)) (P 1785) (T 0x417060f2663380b3d80383be6ec573db7be211e5cd5379171c3d2412803e89f52d) (S 0x1bb5a04406f341413c563))) O O))) (N 2415)))) N) M))) (P 0x8625e982134c2f8b5147d)) (N 0x24f7a1ea)) (L 1408) (L 1408))) L L (u (S 0x5643c5dd82c4b5bd1658c243d956eb445e78985a2a379af19dd2ed465e17accfc232c404957fd62118) T32)) (K 2304)))) (u (u (K 2204) (u (q (T 0x262724b24edc21d57a359a7802e3a8336605c2631352eba21d7e2e7eb966f8e2c43daf579ba432bb43a4a40ae3ebb1b8e3151a64fcfcbf4985bd448c6c79e0af9fd73098a706c7a46518e21a) L L (u (q (O 0x32d77e51594f1) (L 1408) (u (u (S 0x538cfd8a8a368a926b78db6151f4603) (q M (u M (q M M (u (u (N 2388) T33) N) M)) M M)) (u (M 2215) (q M (u M (q M M (u (u (u (P 0x142ebf4c44f37293) (u (T 0x1c856e5d6925accefa1bc482741b9a08b52c56744e098c33f797856b37f7714f44bb5134fd8d5950734c7aa0f6f1e213281b98dbacee80c2eb294468110750e5) T34)) (N 4037)) N) M)) M M))) (S 0x66013e5124ff02767d64b75e87932c5e01b73fbcd72db99d095)) (q (L 1408) (L 1408) (u (R 0x1a15c79f9b365cdde016c0158d390cde2bceb7b3151a7d18c74183083e771bca4de548179f) (u (M 2215) (q M (u M (q (S 0x2115debaaa38b6fb40ba0e07cda0bb4c20cc296) (T 0x4414dd9b0d8462250786384aca3a297b13444ee66a760ff4dc837c96bc5a747b19149f8fad026fa28badb0205547a446b20cc620276ab906f25d7704ef8a8da5b37a0637c77a7803c4) M (T 0x309950f8b6722b82e9efa483f6))) M M))) (L 1408)))) (K 3975))) (K 2220)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T36 : B 59 6706726678926379959414575535357966 :=
  (q (u N (u (u (u (N 0x37f23) (u (U 0x6ef3f19a4b38bc76c4157c98c160dcb2d3749f1df321bf5515d664d826d993c33696abd5a92595dc145144d1769970353a40dccf439a45c1c538f9153223e0250e18cb812417) (T 0x1e6c80a5756c0aea0fdb8f336cd0a49ec4114ce))) (N 2344)) (U 0x3b392961dcbc46e1cef508893c41ce6d3dbc01ba708c0a428e9cd79201306bf1680ff772f22bc4053f86be2c5))) (u (u (S 0x49162a78a8aaec675ae22d) (u (u (N 2415) (u (q (O 1822) (O 1822) (O 3800) (q (S 0xbcc000c10247f1979) O O (q (O 1341) (q (S 0xc15700137bee722988222) (U 0xe9ee43482c6758f6301c4a2bf9080f4e69fba250fbb87749e2c053d243bae6fd1f8aa12635e9821a29987e097833c282f31c368064012c08975e05ad0b60b8e251a925c) (P 1785) (u (P 3978) (q (u (T 0x804762b98053c) (u R (q (U 0x1650508b3d59c26d514443c8b392b417962b1650c53db6220483f8419a2fb874b27d) (U 0x1e584db7de756e827a8c62b9c732264ede6864925e30db3cf50b8455aca73478872c18f75374213) (S 0x45317250) (V 0x367905ebc1a3d61da445b05cb058ebcfb0c7d80fb9a67b0500473eab219f31b767122a905cb5e61514ac53428e25c7ef425d3b42dd560f0ff7c1bd9cc6b18aee3ea61fd697ca7578)))) P P (T 0xfc98f1c2ce308aac1e903977773b4ac)))) (O 1341) (O 0x20e31)))) (O 2113))) (N 4008))) N) M (M 3936))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T37 : B 54 6549537772389042929115796421248 :=
  (q (u (u (q (S 0x6e44927ed59c923bbe7448184213272e) (M 2251) M (u M T36)) (M 2215)) (M 0x2e021a3)) (L 1408) (L 4039) (u (u (q (M 0x2f793) (M 2251) M (u M (q (N 0xfa4db) (u (u (u (N 4008) (u (u (q (O 1822) (q O (q (O 1341) (q (T 0x50e03edd629b7a3f1032c93331b1f2792a1eade8d66490927d544a59962b2c09f24099bbc73913e1df1a0eccfd6741fe550a9eda1ab) (T 0x144a0f3d0321) (S 0x100024929f) (U 0x7b49962552ab3f5556e41622fbc9e90e4ffe8ce49daf096bf60ca48ae55718c417a5c70609d42d1328ffc089d725f)) (O 1341) (O 3752)) O O) (O 1822) (R 0x9875f129c35a13eca1125)) (T 0x168b91f6202a7bc044778cdcd0e2839888cc3c611ac2ee637ff4b2f912591ae77615be75a)) (u (O 2113) (q (O 1822) (P 0x1fbe843ab) (O 1822) (q (T 0x3a134cd52319b393f6935e877eda5dd7257d018c466592214ec642ebebecfd2de621698ee47ec99ae275c8841b12afcea5b9c969feb34411ce7105e39da) O O (U 0x55b071124fc9c11d1db711cac981f7f5011577400190528ddde3a2dd63194a1b8c5ad0eee1ce08a)))))) (N 4037)) N) M (M 1892)))) (N 0x102a5f8259)) (L 2336)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T38 : B 75 28805171749199494317355409230139132454834212 :=
  (q (V 0x15ff15f4cd15f59e8aa10d418e9d2fa60c1) (q (V 0x1e164d6c29ee61c5fa042149f9b4edeb03b) (S 1498) (W 0xba5c9aa2ef07653be53a51b4b66677f9e8a7a268da9380ad044e720a92f23042d90071c8fbcf163af3fe4e14fc2d5e34d30ec) (V 0x1bfb5c434c365fe587f0b2d7ee4d756b67b02bd6346769555dd1a58260c1)) (R 1557) (q (S 0x29f3c0) (S 1498) (q (U 0x7bbd1243c7d6f66ae710331) (W 0x4b406ebfabad8ebd161d1d2577aaa4bd4ac158b584e6e12a4a03f66f5a6ef37e6afbb89f2f58d530ff89563392e3148) (S 3855) (q (U 0x2189d453a293) S S (q (U 0x4205dc70109) (S 1175) (q (W 0x560bec2051d0261c8823db497ae0d517d2bf1c2b4388eaecbb24f22dee8aeab0d9fdeaa165d718d6fec3c1de030dd) (U 0xeed2100915784212) (U 0xce05c0a7090) (q (W 0xc00fb482937ac50746c748e02bbeec6484013fbcb30f1db356904e246aec39a05794c2445) (V 0x1710ef927f212a252) T (W 0x7c4aa33c05614547d2d78113777dd63b356e0c4e3c094a1c69f5a5879714aa9d6c8ff0699ec824ee4393))) (T 0x11103c3)))) (U 0x45fd8275a9338)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T39 : B 76 115220686996797977269421636920556529819544211 :=
  (q (q (U 0xa0b7c2c3fa4a0f8) (q S (q (q (T 1124) (q (Y 0x4fd4e90d20f29a8d3b3e3a064fc081cd4fddf0ed35f2180accc8f5df21513c7c5967362150938e5d6325a6d3f20d0) T (W 0x15c567d59ac23849522350ee8ab2cb197c9ddca7e3114) (V 0x172c2a75e9afd62a718041e)) (T 1124) (T 1124)) (S 1175) (V 0x5b8090c08aa8371f1060e6) (S 0x1ceca)) S S) (S 1238) (q (V 0x3077b2640829965ef2728) S S (q (V 0x1f3efaf686f35267cc433ed120c) (S 1175) (W 0x10d414c370444b94487ef03f0dc23964c2969dab256ebf48e1c8a61df39d86a9e9b055d6f42e370af210c51ea3a6a6cf9b282534622f843411a9) (S 3689)))) (T 0x1f0fadf48aa020d345) (U 0x6e7f1a9b0cd553) (q (S 0x6633272) (q (V 0x53f2c7e386f310961c251) S S (q (W 0x58bcacfd894fc9db69314688a8963dad14948c2332ea5e22f1add38bd80a7569c87e78cf1b10d9583452ff) (S 1175) (V 0x9334cf328f8665c1507df456eba91d7ec074105c7faf7166d05241313d9) (S 3689))) S (T 0x1bf2b43d)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T40 : B 67 439532039630119237020193622286058539655 :=
  (q (q (T 0x16c687791894d6b3cee7c22b1a49e2d2c307e1855e6a9c6051d19ddff18ab7fecef42b7f4c06fc1782407) (u (q (u (u R (q (U 0x23c1cb12076645d96a524f0ae5ac11e8d0e0260b234f5a780f250) (u T38 (R 2066)) (R 1611) (U 0x1e026c7e5ff2e5364d60f615a19af65e8cb58d555c696e476809aa45fde31570ef5496882c22e676c1a2))) P) P P P) (U 0xc3da25e2596ca0a5aaf94a508e40b31d1b15bb1dcd34037)) (P 1785) (S 0x2d11aaee2fb8c80a288)) (O 3752) (T 0x10f109e8d95bfcc1feb6f0ae5100e74f21a10c) (q (P 1785) (u (P 2118) (q P P (u (S 0x16825ee9e4394e16801f) (u R (q (U 0x3cf7118f2621fee8f35caeba39b76ddfbd92fde391e6acc461bc21b2b48fbfa465aa6ea64ac131b43c5) (u (q (V 0x68e2d09313c1a14697bab3a788eaff6f7cb90a4) (S 0xf53a322) (q (T 0x1603f3a7) (S 1498) (q (T 0x30491f90a2) (q S (q (W 0x1eb54aa3064194e442afdaddf123fefb67374eab17280b980295739767ba63728ca608d4fba074c96c535002ccba345a456c2e36da7d9514c1f521f9dcdacbf098) (T 0x2b8cb3ec) (W 0xc308fb40adc4187cb53a28d90290c23063d4) (U 0x21ad6a4e4302)) S S) (S 1238) (V 0x4aa1ab7994912a5ac955f2296cff3fec2185ea789a37890284e0074a651b6d5a32d299)) (T 0x2fce2387)) T39) (R 2066)) (R 1611) (V 0xae4429cec4e014300d9531a2ee6188d079a42309b168936edabf7272edc6af17f47ca51ef)))) P)) (P 1785) (P 1785)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T41 : B 65 27470752476882452313762101392994083970 :=
  (q (U 0x5fc082c54edaf3899e41341daf388622422f2ced5cbb78f645b3cb041889ad5d48790dae0fc067924c6c8c1331a70ec0306bcc501ce3568f8548f0fa8eadec20ea537918358bd2a612608) (S 0xfbf6b3fff807609) (U 0x19ce4f0c3e5ccf88a1f27cd5ce02801a9bf34695d439eb03576620cdd25402f0ead566136f36fd37f60de584e7621a10ff40967d1b2dcd80d97a4bbfbf464) (q (q (O 1341) (O 1341) (q (P 4034) (u (q (S 0x1a23a62b23688f8b1f93a9730602) P P (u (u R (q (S 0x85c12d2c256) (R 1611) (u (q (T 0xdb6fb74c88056) (S 0xff933db) (U 0x61251270ba2a43739902c6220) (W 0x5f4156e2810ef2f311b0bb7891a2888b62091be6564605d2121251599c61f85d9073d391897aaf792b29c83374ced98e59f64d923d)) (R 3761)) (R 1611))) P)) (S 0x14e8c5f11add52f72ac77f4302)) (P 1785) (P 4034)) (O 1341)) O O (q (S 0x399e24de3edfd030) (O 1341) (q (U 0x3635eb9791a4a6b718c0bd3c783871f981a40a3aab01f480126cd5071ad16fa04899682c1cd6086cb347e6cecc395c3b9) (T 0x2c88e164001d22193236aef06d1734cee4307777b8130782bc413) (P 1785) (T 0x1d219aa0753b98fdeb7793d61a39e40ef78cc61ba45db03171c5cd6b3d53771d48f78f381193f35d9fef3a46210c1020e652238aba24b6b8c368513644327c09bef26e)) (S 0x4c9d5567f7afe9c0e2d5376))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T42 : B 57 419170417432898747463410970962434 :=
  (q (u M (q (U 0x4af6246baa0e3b7c1ba642990495ab17a738cbaca6e824026697de135a93ffc61131adb2295f283ba92a96db3e56676a5703346ae73c73a49ddff6e5d76a8e532f6) (u (u (N 2388) (u (u (u (R 0x19fa6594d4) T41) (P 0x60b379bbb29c)) (N 12927))) N) M (M 1892))) (M 5556) M (u M (q (u N (u (N 2388) (u (u (u (O 2113) (q (P 0x8bd436d) O (q (R 0x752193) O O (q (R 0x623442d) (O 1341) (q (u (q P P (u (u R (q (U 0x9e7ca7a88488c7093e675f64cc79d85d144f81959c9004f686e1251d757e4c4d88628b85d8d65c0cf485bff95a4c59766bceece054) (R 1611) (U 0x3b3fb6d7b817c46da096db9105fc408f812f45f60058be57b8f2086e3fd7fb557e2d9b94d0502a2c231c72b31f9b2e3b0187b302) (T 0x39e9aaae3f9))) P) P) P) P (R 0x18a5c33c) P) (O 3752))) (q O (q (P 0x6814a2) (O 1341) (q (U 0x81844095a343faf6208a2ec097c4e38c6fff4c7c5914b991a81b759836aa4824e7b4fba5c58e5cbe9bb4ad94d2b4) (S 0xebdc67c3db61ea) (P 28843) (T 0x102154708c3d0bb2d334265d18b61914ca59c84408)) (R 0x76d77233)) O O))) (N 2415)) (N 2344)))) (P 0x14d88540) M (N 8412))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T43 : B 48 1599008245212168683866161235 :=
  (q (K 1431) (K 1431) (u (L 0x17df1277) (u (K 2204) (u (q (u T37 (L 2161)) L L (u (q (L 1408) (L 1408) (u (u (q (M 5193) (M 2251) M (u M (q (T 0x9a37e379b640eb1fbbfecc16b252313d9) (u (u (N 0x5370d73d) (u (u (U 0xed527e0f5ebb590297ccc4583ddb59c45a633d88173a6220a4cfc73cb75df2cd04aa7f60bdf7e995a66a) (u (T 0xe1c66a5044dac740312d814ec33aae21a26d928b21d2e932a18e16741cd704a2ac1c2950a9bc8f3ef72377c78ed28d7cb465791c8ac9cf9ff2ee1f8b1d3e32afe070ceeaedb8bf658844de7f5efbeca35b4) (O 0x26e63))) (u (N 3968) (u (q (O 3800) (q (S 0x2fbbb9f65cced1d8e23598461301) O O T40) O (U 0x178b186d928bff73dc5a3ede23261e9c5671d95f2fb85e193b6ddc8dbb2fdd6d523e02461a1660eb76b2dd99cf13041f1645f9)) (O 0xef1f9312))))) N) M (M 1892)))) (M 2215)) (S 0x1ce2da0c6ee330af2aa9761f40ae11ccdecd65161d1ab76a6a7708701de2d93af38077a8971c735fdf2f8)) (L 1408)) (L 2161))) (q L L (u (q (u (u (S 0x12b4c8ceafaa0f095891a5143) T42) (S 0x4241dc74975b21d7da8b55615b1e8fd18ca94cbf3517434f3e45b59c5771)) (L 1408) (L 4039) (M 0x64d0ff)) (L 0x20ed8)) L)))) (K 1431))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T44 : B 44 6246125957860033921352192 :=
  (q (q (J 5774) J (L 0x70da1b9e18e43831fe) (u (q (J 0x2ff47) (q (K 0x67f73) (P 0x2b598176111e9b2fe426e4136f5325c358) (K 8044) (u (u (u (q (P 0x2c46f90fca97cfd8055a027f81de26e6e00b) L L (u (L 0x2d8fa5d1) (q (O 0x1b5b12a37f8096b248a) (L 1408) (L 1408) (u (L 2336) (u (M 3845) (q M M (u (q (N 82673) (u (u (O 0x1601df) (u (S 0x4f8618bac28c21dcf0d29839d6ee5dd54d386d37a777fa85e0da5a58f2649177a8019cc32fe1e7028f32a57a5b01089513b2ea789f1a609e0f082802385406a8067842c6e85d56aafd3cf972582e03339228bd63542e8cce984276) (R 0x568c9c6efb99af48100d4294bb))) N) M (N 82673)) M) M)))))) (K 2304)) (K 13007)) (S 0x64e89c987b1eead586dc8c37e40b1d30724e7e652be1746183dad9fcc89a6fb5d9))) (J 1491) (P 0x197bea929cfc0e12ea9cda69b4855982c5009db8d2af2ae3b75cdb744cefd5ebba07860168563cb716b7e1007e)) J)) (q (J 5774) (u (q (q (K 1431) (K 1431) (u (u (L 0x9d18f314ab) (u (q L L (u (q (L 1408) (L 1408) (u (S 0xf1ca054791dc19ce0fd0bbdddaa70d) (u T25 (M 2215))) (M 0x1b4d2633b)) (O 0x162d4f375544445)) L) K)) (K 4075)) (K 1431)) T35 (J 1491) T43) J) J (J 5774)) (J 1339) (q (L 0x9ccab2f1060b) (J 5774) J (u J (q (M 0xb7985932dc229) (M 0xa763ade6ec48c5c87b710e2d6d1389fc7660d6) (J 1491) (q (M 0x178847db425) (K 1431) (u (K 2220) (u (u (q (R 0xc7d20414995d9aae0fafd33dde51709e2b4abaa78ccad376b025d28e5382219569ab5f2396eab02e6427032ff758b7eddb3ee570c12d54a6f27ae094af3e237c7e5bb82a7277) L L (u (q (S 0x1a27aa9263b0652511d32c02d180669a69f918e212cf5b35e13fc45f790f1558190077c39eb3b532bff6350) (L 1408) (R 0xb9e918dc057d2046295c9712138) (S 0x36b52754cbde36c0f0d87fc1fd2dec59e0ac7103dca920812fbfd247f5835fbc876b5ccbbd8046a4ee84d668f6c9289b5b0d99d436fd5cbcfc5904b97f53168c0ab292f299f980355c9a45550c150bcb2d11b34102c)) (R 0x569152b793d826cce340a75fdf340da225))) (M 0x1a0c824e)) (K 0x56f91))) (R 0x1d23b123a8ca56b1eee79657829580fc29637c0f5a1fc636675230bd2e364ffac7384b07a7f25a0032974dd6dbb0044ce9c5c3ec405d824171b75e17f08b87cb666ba42a8c8137cf227c))))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T45 : B 26 90893095444480 :=
  (q (M 0x2d2c8750be3a1c205acd9e7ffff8024e4d578ac152db9e2c8c1d9813367c569d4b75c49fc67902626f9e0586e30f980e3d67342aae25643a823324c1974059dc5ef4b483a69868c18820ee5ac621e13e12fc5773f5e321aa705ee1b7f73c99a6321c044ce680e31bc0e728145475ea2ebc9f288c9aa593fba8eb8a6626af6f216c6659730f613df74d3289eced1ab8eacff0bf65bfddeca806bf7fa89eb00349330d) (u (u (u (q (u (u (G 0x59f83) (u T13 (q (G 932) (G 932) (q (G 1497) (K 0x19eac4978441a3081e0) G (u H (u (H 65884) (u (H 1798) (u (u I T23) H))))) (G 932)))) (F 2420)) F F (J 0x9bbd68e20aa)) (F 3016)) F) (F 18851)) (E 1458) (u (G 0x295977731) (u F (u (K 0x2a74620071f7428a448240f9243fb7a90ae9) (q F F (u (F 8072) (u (u (q (q (K 0x2eb4b8b680811f3bb) (u (u (u (u H (u (u (u (u T44 (q (q (M 0x4cd789747a) J (J 1984) (u (q (J 1491) (K 0x1376735062) (J 1491) (q (K 1431) (K 1431) (u (u (K 2204) (u (q (S 0xef4f93ba8c293889948502bd8606cc15f82fe2800cbc069cc5585f076874ab6bfc065b1cfc614bc2b56dcdb7995982443d3373b77f8bf94c592356a8805079843b4d51bd6e7cf1cbc3cfaead157d265fe1b16d336a22a46fd0370d308b2b9c2ac99f4902db546f7946ae88eb) L L (S 0x71dbe91aed2e4c6c306a93868941ae4dcfc9c0151991176203e3d3516e958194b40ab356cde67f768f16995c862b8dcb1662b8a1cfba1de)) (R 0xf1f2464e058f4afd16a8548))) (K 2220)) (K 1431))) J)) (J 1339) (J 1339) (R 0x18f886d2223970fbb149bad3ef84e8dd4178821e1693bcbb470c7a8b64f341a61743a53aed937d70a38eb63e9fe7a8099a853d2549b92477ed35009c4001))) I) (P 0x4b15cc5b0f5a1ea84a7130552b121559159882416892c4b8787a2126b9fab6dc4e9dcaffa9d956c5edd64cd4320e68ad251d56f5b911afd788d5e4a8cc7730a1)) I)) (H 1798)) (H 5267)) H) G (G 1497)) (G 932) (G 932) (M 0x359f1e89197e5e130a025fdfa6d207)) (L 0x19ab72f6d5ea2cf38a6c6e764811d83109)) (J 0xe36b9e37aa79e132))) F)))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T46 : B 13 1354412 :=
  (q (q (q (u (u (q (K 0x132fe02f4eaf24a6543b9bdba2bc48dbbb51901eadf3f7485c53edb7006181e476393fd3f898dcbefcc72435) C C (u (I 0x26058ca2352f196e5eb177815d43427d2667e354bec188ebbbd355ddb5dbc47aa34d1870d907c76fb08aa2410185650ce3f0a9fc586b94e2f74f6ad8411c68bf18cbd67a6692cba2590089fff73b905a1f2423) (u (H 0x208b506ca6d417565476b268aa9d483da82d75e1c409c4c832b8e0c0d836) (L 0x16e697d02eca341364fcd545ba3f471db868cd95395ef46e53972579bc040c69a6406b58228578cd9cc1d28872b752efec9728d0f708d6e2e1d7b502a8e865bcb7866001798fc1d4dcc5380eb2cf91230b8f41836250ce2a952431a33fa07f173b13ba5db473a977265b331e4d87b62086aac1ec5a0ceedfecab110c3646ba02ffbc1353b52f1bd3cffa451a1521bb70dcb0ac67ba850cfc9b31baf52b3117f44bc85cf2370e0c6817ce25d4b4b9f7baaa8c1deca9b6b0efcd3cf83f8de011255f19c4c583964cc22a7f722e59822e9157ef73f31ad7ae3eb7fec08ce5af446d757a7b8547052f9b64073e63233f9ada460c06c5c6379b771e82a93bb59b54793b)))) (D 0x416e3)) C) C (D 0x1421ea0f0) (D 0xcc19123f)) (C 2293) (H 0x1efa5dac11cf1b54ea3d41e44dee8ebf7a226f2ed7984b54473a7bc5bbf9043181067afe52657505a470bcf1341) (C 0x218c631)) (C 0x327380) (q (J 0x62e59765682b198125a6b6a5cea87d6b29ad2aaa27cca203383fdf8ab4e1972ffaa895b64a6817eeaf80f32dc5db3e1b989f057e0ff8211004aacefe78938d7b16765) (C 2293) (q (J 0x13ec069a11030464076847c165b0c45b14fcee277f2a236309cb043b4913d9f78d8aba0e08a8c80dda5e463ca15972c211dcd34bd1cba514276d392f7b8040136bd5981daca712046a92e8a36029e321f682877cfdc8049f1d6bd) C (u C (u (K 0x41fd90d9bb57cabd0a3b3963bf1b7aad660bdb976a56f86e09cb457a9dca50402c1c4e11eaca7c21ca42d110fa9dfafb691c316650d89ed0a205987acda760fffbc44052984de6f89813e389c566f064a055ce2c94829cdd4384b106c867474de663539496db08b6841677a89fabc46edfea548256b3f51308ec43a31abb899170b4e12c2d63661d69a7276dd62053c2f1d00b48c4371fdc3cf318f2516c1436bf3519578ca52aac9e26b2a9273ff872f8435a2d588ced9a6) (q C C (u (G 0x374f29ae80e2c731397b21c) (u (u (q (u (q (q T45 (M 0x337d583337a373d957e0de7ce3ca84e3abd59257c1f2fc5aecee1962b3e527882aa95acf1a1313b89ccaf0e66251a4) (F 0xc4e2e7) (I 0x157b6c0b04a2e45cfd4e3423)) (H 0x26c25681271592) (L 0x2d451c4689ac7e457ce15216eea98a0257e76496461f7b32b5a4146572927e8c279ca95160) (K 0x12f77b346c3e3ddcadae0e2745cd6c4f93992f845d90b222846f79cb5d35100533d0b05ca64e1e1dc)) (D 2972)) D D (K 0x5d4c1b661f0c0102c03546e8338be6277b52d07ec040a62976cf868aa9323c1b984a7f)) (H 0x481ef72105c2f5c3a9fc5059ff8e7234fbcee8cb14add769)) (H 0x19f1df0e8094d35210c9797eec99156c554c3a755cf19c473c0c1ef3e2))) C))) (G 0x6b3b830106fbc7c4840116b0796b219087b23a5f749b9947e1e4ad274)) (E 0x360a08ee921fe)) (H 0x5355ac0ecca58f905a5119f464df41567e6bb8f135f6f06d5621))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T47 : B 17 352321626 :=
  (u (J 0x2b7ef5691ed6e44db5a4a692771e12c340e9d345acd25fdbf263b8973718f2a308269517fad9377c142cf4b555e6c5c7bb2e51c1a78ec815386e10c740018de0dee7829285839bfc5da5fee40f0fc10dedd078538c9de703c557fa79e2449922e6af7e9a433edb125957a2aef39d606dde9e23352d9e8865431a2e0a1e2011f3c3dfe6cd6712c8e7b63caea1a6750fc894059bab529baa3fe25de6a0a6db96eb6e859388ffbada264b4bd5084dc450788e423e9cfd1b1cd97de08f174738c94515a397b9e9c0a2b17ee93493e6246979a6abf72136c22c4d82f2fbdf513205fb394427c7e6732132b52d9a3e913e6a15bfbeea47ad82a525290240d3c9bb0be68ca36ac3a138a56f9d8dea76d8d4878f831) (q (D 0x355477e1) C C (u (u (u (J 0x7776fae43ddcdb2a5fb597c5f947a6ef0a99f0426ea685cbb7e7ad71ce987ac0a97bc3e6e3f57c170b304ca5ef7347b66cee807df2d32801aa66019c1107949bf182f027a4e4bff02afbc9c2c2c8677686f2a0b49f6d89545c8a98007368637753706430b9e18207007af14629c0f5f56b50b514acd5966e7315c4fef9d3fff9c3435494bed276d66b9a2c3b115a3607885cc509b1d35c4ce2be2b1484db3299b) (G 0xa4ff488cc2eeebcbfc8e12905e4826be59ca9f659e7f9f690ad327874ec6e1beafba69ede8e9aa26aeb18d3190b6402e3c1ae25732754b4c8c77799237ddcc6ffce2bc5c2eea92887d62ee0ba802a1a367c550840764ee762de3931d2e8e05e062af46ef349b9e3574b47375f6fb8bf002290bfd61b6b1fc130967814eabc1fefd6c5d44e69320a7b024e525621b31e4c3bc90ce0b58eba1936e8000189f8624c38c)) (G 0x6d20e96b6cbe1e8b591fe712353)) (u (E 0x618a30e05faac094494b6) (u (q D (u (q (G 0x1cd45f4204af0c36e32e08c0a8ada5e2c4009518c9153316ae3fe322acfd4a508459fba36208b9985a2a505afa2e0804d8bc7c4a6acd9955b22d) (E 1828) (q (q (E 8190) (G 0x205acc62a326) (u (J 0x190138ca8b3766b69769e883f45e2fe12a8b5ca09537556569f4641d0665) (u F (u (J 0x25c6ad5dfe91bd1346a99cbe3dbf8ad2bf0f4f41f638afdaa280daecfc02fb2a8b6ec6f775a49b8ee4a439ffc3d3f66ca69b9293450230e89f9ae27364f5d9413f01444e04191574c719f) (J 0x2a96fba5923e2a5e57bcbd69b36eb0e21510f9589d9262b5b2366c2e5ccb6239abf70699b4af09449db28fe8b215142dd5187b0d58db841c075)))) (E 0xbffb3)) (F 0xa0306) (G 0x1daca647b4442c88a68b26c) (E 20771)) (E 1828)) (G 0x4d8761a2d10452920bcf08cb3551b4245e5beb7b6e5e9)) D D) (H 0x38e51810db03d75be6d034660790e3f6028221db7052f213d4e1a94836609d8f73cc5b24bea709d2a8a68f6eb74d10067b21b75fa7a3baa815725f26215a2310e34a6523d2aaede8cbce07019fd31f13357de77246e6fcd54d19a4d1d0522f90ea920883c2ed18b9ee9b2c809d3882cdc6f4cde808258af210e44aa90f18f1e90e8dc5c3271d1503a1bbe7879ef7fcdbe245a96dd620de5ad6cb165a8f1a19e32a0c52fb81316df908417eab06b1500e521a5072f))))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T48 : B 15 22020103 :=
  (q (u (u (q C (u (u (u (J 0x1158125b1ae8aebe98922943c27d6c591ee6c2c9dbf18dc4ad1f43c22ee10e1055febf9f0b84cb0544abe4a291aaafa596f33ea5c50a92655b0c90803e979e062f5f40e6d524931ab68e45346c739fe6c620d8343714dfca467a2f721f2ddbb1736d57d420a678cabee59b50b) (J 0x4735f953cb774e40b849ffcf2876343f0a429c4aa63049559bd0a82dce54509301619729b6b7d466563b7ead272f4a0f0cf3fd5c0b047190f67f41f9daf0b5102cb4b8f6385a5269721bf74386a32418b20a6e54c3cbcb2e46fd563a878665656def72a507a99c68b40fd545230c068be06a70d90b319e00ea6bfeaf09f76a3135554a968dd86fce73c4ced39b7395efd804bafa5d2399a7587fe16c3d83d802c211179a1)) (F 0x2b84b67afae363)) (H 0x2a36d64ff3d0e3ea14689dc58ddb182e21d0d2d1521c95e5d6a309eb0349bcb8f3effbdfb66cd2c463aaa10f163c1a488758b3681132f43dcb5f4d7e634adcaf6fbcdcb339a823702942d11c13ddc82fb)) C C) (q (J 0x9801a2a7ace011cf27bd1a28a4aee8afa7e6692a97c1f3bdafb4ce6872380ab69de1368457e6a99bdc8c5127db8153c6bbfafd7ca10f0ae305) C C (u (H 0x52c3549f87760533afa7b05bd63cb3711c8534f11c87197ea4943d16a9da096e94a76bec68d14a9d554d70b3e01281abe7aebe94c256f08543bfff067212d982e381e66d26f5e5697444fcf5648b099aefce832d29388bb) (u (J 0x309e692deed2d4f7842aa24b55688fd3799c0d28ea58f1afb1c1be12a8e21468d159b044fb7ad610e9b8cf2db7afa7f956288ca35ecbb585a9f63554a9ee1bf9b12b917a92389f817e23d7eb9dbc3f0cc9a4b4f5a27680e285e96926df7bc67b7f115b531c05d94f7d8ef54f159c872767b8fefc545cf194e421b315b47ad527d5e5908bf7f2842f09c5081eb2df25ccb075b98443aea4eb148326b0a18c5a0d7ee9f6ec1064816bb7cdc29b3af1e54295c03987e2b57fe74b7172a81ed85878b529405f928d3275f264ba6efc80497241) (J 0x94a56a1f6038d51040586598b0506b9d0242e6e0045d70e69f06f108ee0c5d73d40b001c9c776310c800c41e3c042183734e7bae84ab636c64463d9f3e643cc18777f8de22cd8594478009552c3840c7f015cadf821f232fe5f4d69f105042709169e7efeeb78c02584a8aa2574c2bc82a744e1216904d2f27e6b4eddb18e1574a132b2172a66cddb33f6bb4ce56560bdb5e92be893c2d3b9624c4500cfc3094b538c157b1479ed3539dedaa87886d7))))) C) C (u C (u (H 0xd0a41ef8057a80c4443cf8b3966241def3f98b5607f75e3c6d8a57573b0b3e472eee55ff684ad672ed72258f4e87eb90101b7df7ea314ef7361ffac2cc45d7497c72c6c1b35d78f213f485ef3e1c50a071d3ec2cce9f048f0327d83f4204ebfa593c7816f34d5db1ecc2f668022c6443324d9314e2abf5792578b051bf0363e52cd1232187ed239620f342be3c9def8fa1c36a7aaf6c72ec9b52a53a79ce59bd6fe3627bd9a24e2ae19e6268a418b94ed83d1576de5a13ae22548e97678f7e68ced81b6f740e1) (q (D 0x58759e1) C C (u (J 0x29504992cfeed00481da40218f948d121f48ea2e692171f118a6e51896d6a66c6d3732a4c4736d1686a569d2bc1013c8ef71f5f322eefb64a8885ea7c17898a2abde2484e566c6774402e95732db30bda772441bd070b26a8a6fd645b52f941f79de0b6b0215c6740da5b9fa28b3b40a068e3dc71ed6e3b2f43d8c07844dd9156f99ee6b4fe98853aa20aaed2b1a568794cfb8fbac11fb1eb42cf20a040a611eb4a521213b3e8ecad1654f08603db98b1b60dad03ce234ed460db085beb513735ad54ba1bb4b866822834fe7c3cbe189bc637a050c7422d9fa49a11c7cac6276aa672efeb379f211f7b303f23a8ba3ecad5d57b846213d7f1c5fec8f81111966fa18b5e4249c75a6078729a1a9f23d) (u (H 0x104c6e8fdcb404aad779bb6afe66f502d83d7a21f2ceb141b05a1d742137acc40c24a41396556cfc5df3786db20afac38dd1a70f9230f9034ee86a4fe5f552a1d2031551fb387e2a4b5009503075cb27aa9cf858a783f72f7cef1bf96e743bda5e476719dc753a096e9a023b23157b70e0fc8955117c14d1d27b8f5b69ba30ffa148fc91addb634d029049d885bd) (K 0xda7389649bc30b5d9aa1482741df5b338bb785f993b74e67ad7efe92c0dacdb0e64c502e3706c945b2790236e3a7b9ab1117c4b1483285ae151b01059e3bf0b103c3eff8a85b65c96c67a74e317334a95d78fef3353c1b3d60dbb13a5db2a39114c4d8f9184f2fed5c2667027dee15263b826a36c1a9b390ad2b8c01ae0056c50b99327964cacf3fe140a45ad5331d5d00f921e3242c9e841ef7e941ef1ca3b8291f3c71d7f86c44268e04baa83643c77b4fad3e05ce96f05487e05938187a09181afa38421a3d1bfbad494711dda1ad88f6cb4c8b62130f51a5e877644c09f550c089995)))))) (C 2310))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T49 : B 15 22020111 :=
  (q (u (u (G 0x1f544f68846f2dcc6b70b86369e382d4653de03b0c30135267daf66fa2de0d7afd27c196e1c91ac8fff550ebe77886129c08613fa6144501477db9ce1d1badb949b7efa859314b5edcf849d8852b91d158a8e7e30e4789b709e44a5e63d70fb6a7d02591d9b4d855fa05ad9b7945e2617ebf6ff0dcc8f5790c6749a91bdafda0e958699b6a83bba1f2f5ac67c06f64436a2b1397eae64718a975073b149f10d8ee09ae4fafb54169c157ca05b7056681d58929288ed608579c253518430dd7b7f623c1a9f7b86ecd435c85924ac6bed2efb4460c4bf1d1a5f3422a) (q (F 0x6ddfc2f074768eeeb9073a86b) C C (u (H 0x2755eb1c2374047b6ca0bed02cc7ffd6a3612ef99537a00f0cc2d5723ec29ecfd5b8a6a233f9781d414cd87d797bc446909525fd39a5c2798fe48de8fccd52474a94f8deb159e30bf9f6e9e5c3020d856bde3c5d84c3c016b7841c287520cdea7405d2afaeb227bb9a801db76cd9abdd7b294067ffae93e6e1cb867cb27a23b829486aaf6d5a48edff02dd29745f27c302bdadcf6f904a4038bba59437b34fd890fa1d54cc56737f15048908b040283966ac1c434adb56f83a5863631a120dfd2c66bc8f20981081846fc78b45773325a2dd) (I 0x548c8ced3d43b2c52aa84dd41171f18c16dc660e665c72352d4650a9286a9c67808a4628097490fc3f41c1a3d7ef188794cd3f28b321bc8e738b78c8bac4c6d4708d267cf5653aaeb6c61eee671575c03718dcba6623b9f5dd7a8ba40f09b2b8ff8d158bc1edeea7ee2594edf77de775ff9487fd073a263054ddefb0ade5d1ee725764441e7ab8b16562623e860e1)))) C) C (u C (u (G 0x5f4638658e7c4401c97edb484e96223ad18cfc62bf281f7edafa93327d62a29d7b90ea51ec186e39361f0a9e06ece9e897cd53b15b82553f42cbfe93daf02b81f48f6234f853daf8c45593128300ea9f65d35805d2223ca0440592e63a856d8b431a458f8c031e7fb1f239c2664a53379b20832a0b6dddd187cd9870cdc837e91e34756444aa96e006111bd283934f47269a62c463493e4fd2accc2e3cfe4f7c3f241563720bf364335ed5b37c7e27126d351e5b5435e917549a0bdcdb975644e4a86b4362fcb8bba1b865ad0d74e5f2e5480c896ebf21d8928d505bdf04976cd8c35787310289e93e8f0e9ea363ec1c3224d7895df223f0b4b806e7fd7d77ad520382ec124530) (q (E 0x284370cb30) C C (u (u (J 0x14a53a7bd174765feb2f7e3dc70fbe0180dbbf0c8b0e9fdab91576b95d80a292a3419a163d977359dc0860aa34c40fbc1067c828238ca7057ba4abbf3183b1a2d6e42be3dd07c2fb45c51a334cb0c782fcc6a8ddb6e37ef322ad874f3d1cd71b51de48a1bbc510f6030eaf365c816b57748673fad9057f037d4e684804db8ce91daa924f3b53591e3ebe44538d15a5bc9a65f617398f0329b44fb0af4f280e685a3be3cf3d9a5467d9bd263590a7db7a19b52224a9b7cba46b8dc16756cddab99bb3eb5119010f05f9652345a42ec7ed938554187cc9c0c7b526babca8bf71fbef329d14696edf66d7ee108855d6ede1ea7a80208a2e83c2aef5b94b2d6d1c4c75f457b) (H 0x3f7a40e051692804e96a17838d5c7d09adc097f04ff6a88195b1bc2f21862de0302df9e0ba7cdfa3ada1216ae67ab87e76caf51c1520f3b229fe3762)) (I 0x1f97da52079a878637399a94c5725e6f8dd62cf0067ec4b2bd1fafb4a2f285ead40af39d6d74048791a03a93576ebc0e5e862748ca140bde5cb06a3a8567135574ce830cfa6a870df8e895bea3851e76a252e6c044fa0859a7efbbae595362509318d84b5c9a80fa37f29fb680909f25f2ff76895f4c55a4ecbb14e7d2a3df786f2f146a3561b51a2878c19df06b7fcd7d19283133035e0d48338fd72a71c0184aacfbd9e84fa8b4c6a82a26f5d104a6da76d18bc9d953243790383fb6eb5d591b24ce00f66c314a31dd5afc6035de00501920252127a077cd6ac0acb0ce7ff2cd094ad61edec72ed7069fc112cd01640dc7c10d575a50544f29b9360966c0b309d78826ef5aea43847d2d47c486dfc5475f497e04f0271633ab7e68f61680d1871734))))) (C 2310))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T50 : B 14 5505067 :=
  (q (C 2293) (q (I 0x4e36cfbc57b0decef32bf9eb026148ebb27039b6c5fcc001d9a5a7e31ac3689bb8e37daddcbce4eabd16af0f1b285f6c55c721a64496e8c18cf2278c2507faa03a98c1b4c05e0b2a84f3c9fcf0ac62deaee790a82f7df7daa50a39fdb254d691874f57006940ef46ca3254c8d319d0e74d624c9abaa0f15f5633426b1ee969445e349fb90f5c1a6b0c823e7f071df6a27e64e7bd190cf3e90e8231c9575a58fe4760b79ed1e7b080df6a6527d7f35010e816c07f23016843fc1bd8d19cbd7f1c0e52005f8ff2444d2da5f42bfa7598385437fc0e6bc3a34b1da6ea77d98d3a71f756f7d875d702b5e16b457ee252802c2bc4769dd0641bf4551494ba519b18b4d6beb9c4b19a5df0c0d4c1d7a9d6eaf1c3e0b59987f573f4c0bc) C (F 0x99d7c1dd4896dd8b1498b905de90c681f472480e3) (C 2310)) (C 4241) (q (u (u (I 0x57f04bee98d2ced61ea546ef9eaebc264d6b212a17a6650a52b3cbb6146db6dcf30f20d471d5fae85f459248c68bc90e82f8ff30042a33a124d42cd45d404c0e28255d5aac706102e98e669f615ca2b006ff59b9e27fc9f97b0370b536ae7ef59e2461975117c142862d91c70e41610c571e0439118f53595ac80a62c511c9d179e6a3234c6cb1dcb8f4253be7fe0084e69dc131c4494348c278e17790da1b4a603cdba946ce0c28378829faacbbb3337de29fe49131c5f15e4e9b6bbbc645f076458b842f8f51980854a760410d400b2125aebc5e83ad12dbc979b0301bad3d09137c8b13966f2d73a911b878f8ad89316f2821d4c2adebcbc9c202ac90492ccb9da93e46e6a721e0c868e3dd14829618bdb2f6d4fabef8aab060f) (q (F 0x141013c172046980fd6a7f) C C (u (H 0x3669df533c3505a40302bd4fdbb4582332e45c595bd2125e609c64e2b2ebb5d07772c74c392cff4a94132ee44498dd46e71aaab7ae493390e475779ae0fa71bd6860c37ddabdc96e759475806b821da1a85a749e4550b7e0fbfa2a3a01aa0ed561a3a20763fe7bb1463504bfc4ef4cf78d2c9d2e2f3e5d706c4c3b1c9274e6dd6d2e40094e930af433187c8868e6049d92325665a524e3050121245e9) (J 0x2c1381afbd20cd5ee3d3cedccff489acc7d6cf5ded9cf96c54b4d6d578de080758fc9431a27949998ea365b129b74c4259672fce78c19bc960c85464ae0fb1bb37d000e7cd927e44845fd6183984bce0daffbc889a89e8eb2aff5036e862a0965b15ec8dff75d4e246f8728ae990eb466769bf19678b8398e10034b8f734192d5eb90a3ee43294695fd98a8ddc9071ccabf9ecc0cc042a8e73cc68500ca7f59a54bcc922fe65b8f041b4aff0bb3c13c71b9fc55bc1e34e2be9c9da400a94719f6)))) C) C (u C (u (H 0xf0e061cf5f970840bd0bb445a163e0268a60dfb5ad42e249d68f0641f0ebe51243d49db9d4668a01dfec6939be8637683aef1ab51f509b94c0f87379a9a95101e44fa88e37b4dae923c38d4721528ffb3c66736777ec45f9c11d43e51571293e539a5dc0070959ec370e260b2c09cfd747a44ceb0dd1823d569667e02b82bade46ad09ba75434c69cf9ec6162a5b510965ac2a2d7f64d7808ea5c66d3a7ed253ee59d407c87b2aaf0462beff9d6080654e20fa750e644f90836945c0348c205a1f76973687cfdb17bb749dde9b1cf05b3c399b5eff2078e) (G 0x8efe7c005c84ee66bdcba4d7e11e41ddb8c386a8f146b01cb0ee15363d59e04208f8d34e729e6c9da094752694b5a4cb43eae28f2149fd1b218472bafb7bddfd35791c45bafa7ebf85aa40bd0dc0705015cd48c4c26b571c1c6087c844fb2a2345dfe0a4b9e3af5306ec502c4c671a0c8934cfceba20030e94373529e5304334673f49dfcac948a6e545a5e60c23214eeee91ad95b094c065fa975ebfa7d699e6a096d4ca77a18911ef2d4e262d256a6f9416d0e7d0d2ca4c5c1a33e23029411e577909a4b83be852704da8fd814aabab41ecf0ca5bb9429fa05705ad1c4a09f2e1684cb375cca66e7803652c23416d5e46a79b794c67e8cbccb3801fc380ce49f7fdba8792c537976db0afc6fc7fe00a))) (C 2310)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T51 : B 11 86016 :=
  (q (u (q (C 0x5568ed) (q (D 0x3c71b6) (q (u (u (G 0x355710ab6b992a41fb64218770d8ef754b3861f47b3ca12a43978320318d3376083da507d77d42a99f3a4f43b6d3d665a80e4473f1a7f8b9340902c366f048e65f5fcb7efa4630904127228583636c69ec8a4aae29f84bcb53f493b96ebc5c1916ce43f0a8dbf01455b3eff8df2edd6b2ee5532bfe8216e25887bebc390c86f5e88f253fdddf5793d883fe9bddf1ac0c2cea4038d4b56b3e45925a34a8342ce2ef5e382ecab4ca8ce6ee9975222bc979b99df59e540a38aef289b9427c6c5519b71c78ec8863e198ac72eabe9cccd116eb9085fff6ef7058c742ffaa025bf2052e9a7e551dd00ce6a7ba080e8f9512770b6c61539172bc371b12c24556f964781fa6b6deaf466e3d73e5fff7b03e92a9180362207ecadd8d811ed1ffa58fdca67041a5be4c99af2513736d6bfecf2550ee) (q (I 0x862a7a9fe440e72069b4a152e6d3cd5713feac262ee5b7d9887b97) C C (u (H 0x18f03ccc2e0f495d51a1d580154fd22a0fe5a7dd0bfc311a01f7cde0f9aaa2162a6ed394bdf328e9f4000db6de98c1f0df83aabd4ca56756f573f991174b8b22b4e02081314d5343ed17b0ae21db306c58c8739ff3b12d5adc5fd2708bdb310be674dc55860e59a555b20b98894f9c94903911ab058f3c40dcc2b81efba298d881f4b870041df51cbd389b4cf2d23c89fc595318e5a8c92675bc9ddc806ed663b7379c4bd9e1b30fb272188a7efde88c2620d1b79c27f) (u (I 0x4f0cdce7ebd64de2ae0e077a16a873d6d2f9ed46ec2abcc122af63ac22c57897772df46290b8582d4f40261f11c5e66e326ade0a33e396270fc2611922334e37ad1645879574e5bc0a4f4c652811265acc5ba97bfdfcd5bc1faf5e9c9635cbdcc6beb34787e8331fe88e322bfc4efe6aba321d23fda32eb6351a091f397caf35c73a3843c7e354e376cb80355ab4858c12bb2d0b6b53b91be14fbcdb3bc5d3de0990ee6123d1) (G 0x3848eb9d497403dd2d59fa3c9b0bbe58c703cc9c6263798bcdb04db1b413883f9ee30a5ed9136b6c1119f4f2171d0879b81fd516c11ab94abe6c816ab397c9b1e22cceffe19e2bb9b8dd8b6ebb752ad4cd30398dfc6f8122c089600143785db8709e0fd16dca737ec9cf9da9ee62cc49a89ccd1f757f958d8aca2deaec4f06c86269f9e3c4081e44fa5b13c366dfceef1829a2f5e58ba08990f5d4ba17996))))) C) C (u C T47) (C 2310)) (C 0xfa24e) T48) (C 0x5568ed) (q (C 2293) (C 0x75151045) (C 9494) T49)) C) A (u C (q (C 0x266e55c) (q (C 2293) (q (u (u (G 0x1e40c79a6299319ff16d217a7bf6c367ea860bcf469517513e4415310cce86a0d5a7958fc8bae738474eb6b98f46a43b6c8d0643d12d106f8d85de9f7f4feb3b887baaf05b03878d94901cc31b759c88b56273a3dce14f39ac1f00fc4c87ba4e073797cb93d39258575061c56c14508fb8b766bb7695854a990f4c779ce1f0ae911444e483afc2114) (G 0x4159ac3371657ded30a3ba3053b37d61c47dc16b8512eb36dbf8bea98eab85b7e57480dbeea314dde9150b275cc227054a55bfc1f7449c8a530e9e372ee93116a35872ea676f62875f3db44c5de0c0e93e2db7382ccd203b832c2062d7e5fad152e27a1ad040ad478fc4bec136a05fb9e787c876651e08f0b9d71181b8bd3a02336108e03876569f734efc0cda4caea4bea702a8bc23a5f2395080dce00c5b99cc97153d96789b0c9)) C) C (G 0x3640b7c47b3e2de4cd5e854e16252ffc48a9c1aabce4d55620d967ef3f54d14002b28b335c7d59e595804dd5a3ed60b01fca4ec4680b7996ecb7572208515363018f791aeb62cebb363e03a22a27360826bd67164a3cbe4b32cc2503e9277ee72bfab44e5340015a086e2f58b5d89783106337f98f1a354c267c1fae72b0394689304d97cdfe8ce7c53b1fe5af1404da1e409d89cccb111728c982598b38c91b1160ece0191e09309f9f21c5ee472c7976b387915841ad842daaf50937e8ad1a731f0b0f3c50eef6664) (C 2310)) (C 2293) (D 0x378ef8f0dc)) (C 0x5568ed) T50)) (J 0x7da2b2f7295e3bf8d595ed322eefa01b72d4eb23e7530a8accc8a7b1bbf487d0fe876ab09663e14291f9e5ba7040a5148e4587bab29f084faba))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T52 : B 13 1376416 :=
  (q (C 0x2b5761fa) (q (D 0x5a0040) (q (u (u (G 0x17605f3245b913d1235ac6d9eaaf648f97ad69611e09c65ba2e38b5ece40513a0b48f7817a80b6516ed8eb0128cd69fe92de9e99e0ae04353d2738a42e6908910610a7076982df5a740e49c348f4a46286db7d1a8cac766dd3d0240323bd16992dd519da783c0640bcba35d8973277a16b5fcb31e3b260d75252e1b7235fe1659e3fb7621bc6a9824d72b50cd508f4ee20609990b79c42c01c23fe98e57a0ac766070) (G 0x7a3a03859ee4e46d8431a667da10a0ba4180c6efb28e1c001bc1101affd68e82ee400cfc5dd8522e5f94db0d00e96e9cea35a1c156518a634bacfed49ff7c389b9e382aa1f757571df1a9c64803f0a9148b49d9a4260b60c6f408e1cef28c2e4f7017b005598b4f472fabca4041655f3a69b0ccc65398af5aee8001dd33caa14981e51c4b293bab855196a616155aca8be86dbfa2a5fb49c9f39dc252862a1ecca55d623b13a8703a4d9e33690507aeda8af76af493acfe658e30ba06e577739a3ee8ba3d910e9363ac3c291a5932f3d44fd)) C) C (G 0x667114f1e193cc4ff152b1f53c2e0fb20ef493f5b0e734597d8f0a63837df94b65e17b7a8c1dd1bcee20e20bdcb61df9717b612f90a8ccdc681b5967b60f9c468d89f7634dd17921ea4ca55b5db1b07e4a381f189e066d21c5231ca3e1e96ee03fd48526c037ba85149a8edf7aa45bc36cb1749103d368a970bc593b3a3c263218ee40189a7680c269a8d9ddf78d5c7cbe712878e861800ee537b041f52ab1e89983907195c993ce0418df222fe7d49ff6dedac2e172bf592cb7c6203551b15e55cc) (C 2310)) (C 4241) (E 0x92f7d4e6ce42777317646eb)) (C 0x316a036) (q (C 8104) (C 0x21b03c) (E 0x3d9cec900103b024e779) (q (G 0xd307124f5e2348d71ed1842826730400b57b1db6104c747d82d495452eb2e19f8d8fbe29aeb53e3acb9a8d22104f0ca2b394d13d79264ec545d426e06f753ee39cae986cf993bf661eca1455af6de35bfdd1e67e1460f33b17fd32f2eef4e6578ce19be9b32f373d99ed19b26274b4c65080c0da7bfc1a106b774b247ed4cafde26eea64fffc062d9e3209e8f0152641c06d91cb4e9f474c6efc6006ddc9e98f40a05a2a99f8154aea6d44eaf8daeeecb6f522b11940efbccd0871525608f17ac4e12ca609d0b86d429b26fbbc2718c13a751d125b464160734906df2dd7cf157ae3815f29b53e91b0cb2dd04068a38a1dcd43dff325284d33ede5bbe6792d1e063d06c6a0800ede7c9f3656bd) C (u C (u (G 0x13ada4b00b4e4cb6f018461acf4554c9b72c5b344c53d4568b77d9f25809c483007f4e0af333ec06fdd6037e885ad78fcee88ac176c518cfa435aa7aea10ac169972673a2030177722e8a215cff3964046aadbc3b4192cec7dc92c0c796a6618e901ccbc1e65c881e9e09c67659447d8aecd20ad030641660d49ae4ba7d4274a25801) (G 0x134ae91fe27308bca83963e085a82c2656b97534342ca63f24a2522151c8b0d60fc999dce58f36272049e5bad5adf5262f0a11b249f0952f04db4e7defa3ea062e2adf14fffcf57741cc63bc7cfcf3fa713ed42feffbe79227fc914d7fd329d6e87c8507a5e30883f790c1bbb2c41d2adc89e4e6f4ed545a30c8c8d5962a7206ddfedf10a9ec720d284ef7b40dbb4a937ce1ff90dfb6ba1034ba8cbb898))) (C 2310))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T53 : B 14 5505707 :=
  (q (C 0x775a6) (G 0x24d04b02ead955c9a951fc6168790d83b0dd19f08b823499b70938570e7e8fa7abb4b8b77eebdba8655fa07431e7218b5c4927ccb70e920a37fa75f907dfe68ca084b2121b29a1bf933d716a4487f455655d7c6eb539e817e57e56f29022b1fbc7070d667c09589dc19bb541d269ff9500e3c44e7b81d78b2224a2cd7a69a14eb23f3d011b3063762333291d0516d9f8f52a596b5c21da57a3d41447e629d7757022283db0e1f6e7368d86201416ae2b1bf2c7db41533a54875df06c9a0b5df6293eb247d1dd3f81ed030a) (C 46201) (q (u (u (G 0x2ca1bb815fdff32ba93041ab5ee1609cc402c56db482d0c5e911f2c9e7b4207e728a54e0a8fac8c8ebac002ac49a0073add2e9e74c81fd40f4b720db1543e619215bd36bf8de2df1cb3a48f6270c56829b5ec759105edd6d29a24154fe5a366724975d0b0b83880f16fdf8850842878c3378456c45e17ba0e8794442b17569bb8a41ea7925730a4c4fac3ddacaf2cb2bffc9321405d5ce035b603b9195c3e428f23f27775582e6f8f31ee93d09e961bf689efe77a0f53c3e4d25ba0f96cc7365d42552e1d639a5558ab6fcab3003c1d3fbe311b7e4a11b3d310e85fd2481da53f321ac0a2e8b1e33ce421f1942fb21515967deeadc56efa8ceeeaf3d6454b1293c539392023e5445f057a179afc2a604487655bb0b1a0c2215d40a9fe7038068516ce8361e350307742f4da) (H 0x2113028fd7cbed08eb6bd16faefc4112020982bd66cbf6105fd94837137db5b0d6226f4da85d0a2a73f18d61197b96a439e6789568d8ac66376102f0e37f6e49060b134c13bae589a4a4c9fa9cc0e4a6011aab021b9a0a0d95b876e6372b6802c3914a76d38722f550961ac04e5235969bb368f280e20c195aa799ec9f6e40b5915e6973dfc0effd9cc0fc7585b6e6498cd0828e7bd2f68bcc0eaa3ac85a20c2b7e81fd5c41705c71bd891fee98f02d7584a08b4d4a2d4b283c47a772079a3fe9938ab186572593216243b9ffab72d0fcf72ddee1afcdfe6b16c6692f4cabc936d6bb0a7480015e252224a9e32b11735892a)) C) C (u C (u (q C (u (H 0x2a387697f200aa776ff70b096f7451727fc7e73e7b786a2aaf0fe2c347bc0ccf234d1d3da2cddef1d09652a916d041e74acf6492451d7244ba10e1304cde31fc03d30fe1e85157c6ba93af3d33add5c108f68fcce888ed60a1652703f682ff978b834b9d470afb618bbedf5a096f4641c89a4d99432454a35ecbc22a4c1b0418cdc5f1773e303c586c2ebd9262c7dc2880d241f0ccf086e4985a8cb7d5e13d056d0f86dd106d767c43f13aa01e0ba98367d35c8166b0dff172085f38b81f6ed1068aa80101d723f34b2fc12956c0f0dde77e10a899862bd79294b29bab6e7686bfc89da3833e) (G 0x4ffc7bbbcaf79fe5bdad269941b4b8410024cae19cd8fd3ecb47c9901d549dc90992c940314be69812e69fc6dc5bc7aa3e468af9808b7996cc1e93c9b1ad13c25609cda86c296a1e140d2d491cb47b777acf8e30e9c47dd829904361d3d41a547db68aa8d1a2f7d9b2e47af9786531487afc72e3c5ee9e078d5c078ddfbef1f43d3b2e28c2ad889a224717f6d8a22500ef7162d895feebc2b210dc7f972e0ff4e046e5df3594e0229e617ccd6cfde31ff1664394b7e781df575180e980c59cdebd7c44e5cb3454)) C C) (q (F 0x23379365bfd1c909) C C (u (G 0x2c44f3d00284753854378d696ba2ffcee82fbe505852ffe51de9254a6f54f6f7a9d3e64a32aa1d0023740a033087fd101e3cf1741f510766feba4448d96feb6f59753ae624545319aee0239716285d824357a2c4656522037c4418719f4f0c705381a024b1dbce8dc08db44bc800c5daa833e5bd06b9865feef4f198) (G 0xf16678e3a758fdbe135410e74fcaa4f009e55bd8133e5fb25814afde259e05eab4dc4e994d5e97b975a90f766b937400a472037b00636544b743917bc0b694178d1cd47b42c9244bf5d2182f55bf3d64b3eedd4185e472f65f487f7c3e4391089f36aff6a9c9c18d9d94738cfe4b5effc91a22d743777db12e01e772a6866db3bb145cd35949d44053a8002a6bfc591416eb93d78faba45e9a74b4133712f42fcf50d509b7efdf2f4c981c9eb07a0b3091b85b13b46f5249cbae0003f1b4b790b02dba43e6ac23faf12f36015b82d56b))))) (C 2310)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T54 : B 14 5507755 :=
  (q (C 4241) (q (u (u (q C (u (u (I 0x730626ea7be5843ea13b8fae775a8966b86bc950b456587728df6f2606eff961b1d301f00d8ad226fb5bfdd7832b32636bbc9ca9be8e13e22567a4e10bea8f209735281111f83cdfba9964ebfdf8a8f43110a6d4cdd1d36d17be539de43cb06c4f2e00545cd421f02a551c9c21f9c1153ebe91779158bc22bdad4020e89ecfaca1f261aab51b4c9c15d725ef315963b75dd575bcf8c03d56e79ea495e140b6f94393c7c228b155648a028718e5d7a34b4c6bf9c16de9069cd60e4a86519f61900ea9bd1130cb51a087005e0def8997e3a00e205a09844) (G 0xe7770cc864965432a77cba7acdfff9294e0cf783af9ea4902806e965e5d54dfd3c2e401fa15a9cb5235fba5b96c37b9fe0cece73a3606f43eb61da08683efaab3d08967ca0ab4a5ef4d0bf33a62f0bf2928e2b8b99487b7d83f4edb6fa2e8a05e5756f67314e777515aa9ca07dfccb1c5b73ccded3a361fa7d3fde93e67578b2c2c66fce45d21813f83a7f3029f82875f25f545420945b5fad2fe9121e6558e3708fef30e2cecc13e984a61b70b2a4890f4d9a1ab92e11dbf9aa6213851c6dc)) (G 0x124f2775d3f904dc1ef68f9ca53259775754827e9429e3635ff45e846821f2aef030a504da4420176c7c8f33dc8cc8b24b50baef0bb3b02840e9fc51817e0542064d)) C C) (G 0x49074e1eed1e9c7959fee3d26b847da2782b9818530f2de51ff0e7e99525ae691654134060d192caba375051411078ae133991f8c610e8e92fa4fd6a9cbdb3b9d4178018223f6f5fddcc8c273783fd3826cdffc340ee230beeb38d2c692f93a57b740621b5617702e5ae8722988c170e54d0d9d57c97fbdd3d2726b6eefc0ea5056ffc01137b135c1b54381a3cfc771200fcdccb0e658b36ad2b75f1fc3b6f3d011cc00e3f9696fe69d16758767)) C) C (G 0x2b3fd553bcfd65bca5893557b68c6fa1220af7e8b7aa96db3acc8654affce9a4a57b82924982a36bce582354d667547300e6a427d07dd7a292bb7943fc613d631bc6d275d955230c74e34f472cf4549c6a08c3c91ebf7bbbbce7faf668a970a58435754ea77d6) (C 2310)) (C 46201) (q (G 0x521ce4d2a5bc55d480b17e3beedb5dbe9067db6882c5ddcceee51f700d9e7ce53014beec896ce61238ec3a3aa6668084d8) C (u C (u (q C (u (u (I 0xbc4f7125f983a022739b6d3369e75550a7894e5bdfce2f02c8c2693c5414d9d7b03de729fcecd56bc47701ecce1cc6284d08701adcdc199b050d8ca01f9c3178456732c7e90260fe579b46b931f3d7bb7a4c9ef54e994f50b4b17e9be85abf3d34c6435ca462a7a437a6c1242ad31447d014457ae537550b8ce7ebf22e4f96ce6085417aa96a1185b5525aecd029c2a0cd82984df4816be6cb9366eb71e6b6b8092ef0f87d9) (J 0x4842b6ff07a80c3d087ff8020c1e606ee9d5171a913fdc6bef3b5d8daf79e0a51fc39b9479fb5fddd3007d381a8cdc01bcb6d358e81ce4730a967a6ba9181d92359e8229df66873f6b674ac80d413d28872f955dc2689aab437006a0b7931befa4d24a6d023acc1a778cc056cf3aca48da83f5dacd943e6212737703dd760f695018d0d89c79151ea52093b8026c25a7a389ccc8a4a0e3acf5a67aeacd1562af7866f7fe7db8530b3a7dda01165bfe70e834086a8c2ec88310f1ffa3acf07051a1dd14662dfc58b2d97c92500ecd88936c3ef526f26e8)) (G 0xd47d25e65bf883b287fe796a43bebd6d0ddbffed7ac7fc047647d514c8a6527425e21149fb8c825fc03f4e33cbb57f6c0968da3c3d88bfff7fd852484487e56b4e0bf1a6895c4b53adb47c4953f48efbc91611472ba8c)) C C) (H 0xcc75e62fba9f51a558691f6b855592526a0ad7f7f941520a9cd5d1de2bd0faf9fa1e76420fe441363a3ebe91e09c8d62171279fdfbf67fc6b07e6377e4f7e23e3e6458f34dc424ffea580eeb464aca0887feb5067723050c92ef398173a5c2efbe0de2b20819cefc6d73efe9c5b4303958731e52f45a87eb01eb66c1534073131896177e6f7dd73759882b1503204099ef89f2c5712d601faa051e35695ce8b57ef9b17ced32f542bd663d3e27ca35bd7ebf464ecfd8870bd93c3324b75fc535e139fbe22796959f0c454d88a7fae4ce51dcc29a51f5e26efa7dea6c4d066fa978c0d7df0180071fac5064f3c3a0187a9b921c2ea119d12ee7042d811cc414394f316fe642a9d3dd))) (C 2310)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T55 : B 8 1344 :=
  (u (q (u T51 A) A (u A (q (u T52 C) A (u C (q (C 0x21583901) (q (C 46201) (q (u (u (G 0x8712c30d35794636c0dcf54c05e15eed173ea63b03cd266c6ee1a5367017382a0c25c28b4944eedd0cab209aebdb585fb0922123dd431299a9f43294746a420003a14a26a2e14c83c38e963443fa3113d46c6ee9d2c3c2f3bc71418a51fb28b856c03fc82353ee37e96a9b61fd379be737d1e17190f0b80d541238166234b77389bba70a8ad22f3ccac66e88a283254bb96302c508a016f98da13b531ceb269cc0393577bc74a4802a8e7b1696e61c4e7b9062a7cb2e8b69309f2542eb0215f3487259fd1dd6ef7b62ca926bee476d7da410f) (G 0xec08db4a2652cb814e83c071bc39f937917be80ff9e01cf9bb5945e1b122b1b671d663ab05239308728d65bb3d13d155304425e6056ef3630ca6ffdd90648c17ca16f27a23e5e6418443942413a58942bfc32dc2ddadef32a5f11997c2819f715ca6c339debf21748a0ebcbad621b12af322dcf2b3dd6d6fe2f6c0b28520e3115a333cb17b039bc3e10f68e2939195c69bb034be986b3845e85dfb8dd4df46630c037a297c4838a608)) C) C (G 0x135b1f3cba59381448cd715f92511905bafee2e225fd226d4b50936d31f26560adf9a1e457c022f0a456e25dfb3a43a2a09a12281905f167db1b0e6de73c33d8f5a46a643ceb24dcbaadd58780f324857cfbaa7502a4d6936b429b3ddf3397c9de55eac2707632ad1b5f170275bb0561a2685347dd5a45205518b1c690cd96fc13a180126025e6955480a2a2434cd691d406d0407d669eb6530f1d171d010e75cf79ab2e1f4274d8a7276b2445ad04cb19f6b267e2e4d5e99aa79c62c1831afc753db3b1af771c3f136210ddb773e9c37944f1dfc6f6cd4d3aa5aabe932eb21ce96522454c524c0def75e735c9793b13aebd21985816327c68b2e949437c69ead145ab9729f7c066f01ec00ec0e262ecc6743704a06554309) (C 2310)) (C 2293) (C 29139)) (C 0x97759e) T53)) (D 0x31ee183b39426b6))) (I 0x5f592225c83cb46b7f776ed650208909de8216117e2986297d161ad40805a0e297a0a69131fb4cbf324368003864a2ae0fec8599292e94645fb535be7e8661cd25074a2bd569019b1)) (q (F 0x1de010b7c68eb073ab2dd7ca855ac3abf9f58c540bf83b1f465ef5488124a905883660c530a79fcc7361488bc0f5eff5d39a12) A (u A (q (u (q (C 0x7b3bcc0109) (q (C 9494) (G 0x1773cbb78ce59e3d577928992425bc262837aec63114538af4aaaeb5ff3d5b43ed2b795d476073834ef7e3fa1ec264ffbd130383d49ea5c58be1b7e93ed522ae6611521d7c436517b061fd304e0374f30247a22955b769fbe5a0ac07bbc82b519aaeb2156f9821fc89e76e777bbe3a29466d34f4aed1911f4a0b015112d7574913f9afe391a9bf6d2ddd34886874f9975752ea67efe4ea94e052b8a2f2976ea5c318e255ef76c88e59fb084a2d159ebdbd577eeb28bdc57f31dc87fb00858a62fa8621d8507436a4fd9cc2be41871) (C 0x3c4c4) (G 0x8bffc85909349602c65ecd59c2eee904c8a2e30554063544c7f1c65952efcfd5422d6a689b18f8a0d1aa493829aadb8b8fc0c465f5d733e70fcecadc2bb1593b5d2f0e4202f39cffee641ccb15ebfd45893489e53fb8344b86d1d88a195bfdff3fd68525ddc50d3e31825c5800cc0701152b99b1342fd271230d97368d8a158cb1a39a0ab75b93b31379590fab2f782a60bd2634507e498ae35b7dd76c8e4ae82b0455fc5d0c570a75a95139506fec4def91008c)) (C 0x61383e) (C 0x2ab523aa684f)) C) A (u C (q (C 0x5568ed) (F 0x288500bef2fcefa9ae27a765a625ccb59dc0bf315dc26dcebcd3dc39f1ae4add62356402) (C 0x47dc3e9) T54)) (C 0x2c1e9130db65b8a))) (E 0x180176636cc4160a44c9)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T56 : B 15 22063791 :=
  (q (u (u (q C (u (u (I 0xe8454f279ebd3e6e87e4df676138416a8ba4cf3ac2b4249a574b724aa4a44a83993715f2d43d62e9ebb024ee35cbcf36a24812460af63b685d54fd0cbc7b97500f02c39f8aeafff60819fac7f0d53f3b597c04087075c0bd2e9840310ff7906f3c10b11b1e9cf1018128db9a3b6e149357d6f6ae0af641d9ddb0c8401a2ca818ad95547478912a55c87f1d5165bd86017aefa1a0f49dff8cc404501250d58a7b79bae95c120d2ce2e6638b0c5d31c58b5f4e0121ae37e715b163949d3df8649336416948482abbe81ed5d97bfd3eb72d0078fa7799f2149d05bf6103c709d92f051a35158526) (H 0x271ac10a168dcc5e87e7a317a2d33b961a5cf4fac9a0dc8a66c2ee79cca61018bb40c7f339c72ec4c863c70f34a248d78e8290cc9801e020555d3ace58226b28d1d026ee78b84263c6002347916299a393c6d12b6b5d73af1a5ccb811e0de0cff86dd6ebefd878f4bd72426a1ef9b22afae6efd5dd14bf20081edfd61c1dc3995ecbc1f4e4592b4)) (G 0x7906018ed4c5cf4e0324cafe29cb8529bf2a41d65355c8d32590099377342dcd5ebaf234a55903f72bf998c007259d2a6e5c13581ed14410371dfa11d9dfbea3401d3106819afc214e824d37965edc43c7dfbea9e218ff936b93ad00f53f22267ff131a465a85f)) C C) (q (E 0x1b071521f10feb47837f) C C (u (u (I 0x43be521d860a72c72b062c18578ffbf6456387ceb1308044e7e805c30b763a1ea15c9df068e5c5ffc5807fb30f1e2b64edd60293bc8e91deef5c5c369f0eb87ef489f39ddc6a0f9a8b1588ce0839b8657ad55c1edf94b1a349f169ac25007ab6c6275bcd5d9651f0dce7bc68e1827b3548e3d82a0e52655f7f879cb1541f9aeb55a3b61adf5cd1a3a93a48b5b2c80a8c4fc73b986ef1b2d60e77d8a5d6238e1fe1ff4bc552b8cd656e23f6d290059511bde89e88da5ddfb3682565e512f0e96551f99deb5d52ee8dfa89b14a0df) (H 0x3e94dda6b676f912bf58a68b98184568e36f44e2cfaca0b343e5c7c2914433ce33a5f465a9341c07f81c8625ba4af8754e000be2776d016d202a20baa846b6a777e32f158b53eec7d86993d33c0a25bdfc3f1169a0181454f2bce7d142c7)) (H 0x558522f9c080f76f55b91ab934999fe34dbbdd2880e0dda43a6349194ee38199209bb63d8b136c6bfbd9263161178bd9cc4927dd219f3ea3187dfa0c53abb324e82d2c24889ee3f6a9162095ef9ab27997c5b921fa65259a2c694595a29bab138a5f14894149c0e3f5138ce200c1a7b3bc19e0bcb7d1875523c51f7363452ea25010b7624f4c61a1fe1834316674dff5c683bbffba40e183df711d940a670eb474c116692d35d3e4206a664cda49bd610f6b656c9f76f0ff4644be8ddb743a68)))) C) C (u C (u (H 0x2113728a5ef7e86da663f56aa953dc5a0e26380c80912f1c09ea7b6cc25176dba16cccfe94529f0022736d857d3c24868b206651d2a34bd2b11f7e352bab7989db5d6f6ff05bc51819a4ec7e47e9a1761a57f141052496a75946918c0bbc50e60a005e71fcd583301d7eedf7a0859f267751cfa1711103dc765b) (G 0x194a9ded2cdfbffb2894f024e1b656ee344dcfd362b4fe0c3bd590e9d37415fdc9c2f455263cce5c07440c20b1670112e7999b41539f2f07f20ab9cf974901d6bcf93ab2d27bff44847899dab79c573d24c710098cb3701d5f8d6d1f4cd0e93beb0e1d94e13aefe3cad2621eff1e8e07d85a95bfbbefb67cb283910482b62cae3a40289ecfe6387e99668183f3a976f6caaeadea3d2c8c62e5d4c89fce3e2c9216502c162404ae3823f0bb961be0abe08ca17f117))) (C 2310))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T57 : B 11 86186 :=
  (q (u (q (C 0x6e607d7) (q (D 0x1268c05d4) (q (u (u (H 0x4c93290919de23fa3e127802093f71773b89b976b9e619c493cc8eef9832f9954d145a2bf56ae6281e757f828d5a94c11c049cc774a60c6730736a9bb43fdb1ba018308690ce9955eed052146bc0745c84ba23a1fb76f76170c9316b49d19af4589280ee709528ca26756e2ad86d1f9f3dfa50fb3d4363d5d913ca77d48c02d3f0e256126ba87229fa3f45a44ecfdc0c354ae5cf316a08b4b4acbd2859cc) (G 0x171ac8867151dfdd1f62e72cf433c53ad7162be60ab8daf90e63bf788c5256bf636d6f947a7676ac5bdfde8175df5fab4ff269fd5b0ec88c424fae0d9580297228a4eb36d5cdba4cdd8505748297af1c658a68f4f3c053e3ed31cc5099a3618615a4a69e2ee185dec682d6e6ad79b174aa7e519c324bdc16d702052faa8432a677e04ab1ba2ae0f34efaf4c3ab9c33c334470b387b75bb10323d7d5db9dfb1393)) C) C (G 0x30586d8f80db72450e29a31673d552dd4f0c63f81112f59e30260720687cde37f1e227e7334f42d690e0fdb91211bbbe9986db0463a95114afefa9e0313b1eb2229f65d6bb2a5746a6a04ffd99d43338edfbe189587b0452b36062515fe7d41866a56f6e9680b540f4c4d42325dae65281bfb1984b923b3765296f9caebd262f5430e0ec8547867a28e35f2a852ca76de4b6b43c) (C 2310)) (E 0x17a59e632e65864) (C 0x4e60a)) (C 0x5031e052) (q (C 2293) (C 0x9a2e324e4) (D 0x144838c) (q (u (u (G 0x16b727b47319f4cbe829706f3b29cdeabd15da1f650278804b7922c5f2960a21e594ab9681bcdfa619dfb65c2f294b1b6e172e993fbc91a6372272f8890677abc75c2c38133bbf2ab53a30466b198c3d8f3a9e5bb040fc76e0ccc6fd032046f7cdd1d5eb6399e894b68c9dedc93ffe0e356b5f7a3a5e4a9014a69fbb6b9b8c2b6a8687b7f34b870bdd15007897c032db74a791f90cc33b33abff35b01152eb5ca716ff102eb6aa03744032ed6a3eb0d27ed8452a62e15b07ebc46cc93766b905) (G 0x37e11d0f83cb55e45ed3c2e7e3929836ff3ecb17fdd41cd502240efbc1aa362e34f2a5bf792772d0c630322c4093c7ca19fbe7313b7991b8a0432a2ddc34093125f27c0970a29cfe5585151bd44eb8fb81e7b4f98fba52443ee7f41941dd703bcc25fb4629cbc8323e3081)) C) C (G 0x92339020beda949d4031efc77eca4701ddbf746aa59164209d43ed02d2b1e6d3c72c92f7bba7e2883075e7f5410e3bbe081976d7a1bbcb4d4543997890a5a92c9d71d00f3abb3ad01f48e00b880b3c37c1b3c8aff26b5cc9898501aed6adf980de4cddef2ab9030ba4684e9853d2feeea24cb082f6e7aaf098b3b474cda563549ec810d4e636cca8200d70bedd5ebe34ad6448a1cf43e3fbffafebfdb23f89f07628e843053889cef155b7252bc68162f557860ce6a4b8c09b7288) (C 2310)))) C) A (u C (q (C 0x1dcda438) (q (E 0x92add76a097) (q (G 0x1f02cb6096192ff9e38a000c8c4dd49b4b8db744eee2415107dbcc3301838c164abec9a945059c97c5d64a2f2e21537b355a93a6fe25868d9663cb84cf7a91e96edc4138911f937761c99d67c1dc377b189e575c45ffd5e48c7cda7a167d079dedd3c276b494210d07d30d285c509f6c5e63be5c548d4ba491aa9622a5bf2726ee8535f709a6393fb9627c38c71b0014ebf7c17bf2d4bbe5b277ba5eb07a1140ddb24dfa82a933b868017b9d2665a808765de79eb642aad67c913ddf0facbcf075d68fce1e276d3cb9558a50ceb901250038c97e6ea4748e096927a09c) C (F 0xc4011db57acc2ba2a9c6e2aebf001ae3347e1d02c26ebf7cc1ef72805504985c74bf3833d24368034f038077bd7c93823e64fb3fb425acf025bb28536cf49e0d1933ccbe4da5609eb15a448a77e891fada9232afd1f494d6b2745a24b35f21e) (C 2310)) (E 0x852267440e) (C 0x18c38e)) (D 0x3d3ba4476f) (q (C 2293) (E 0xaa4219f652cf086f) (E 0x7fc6cb6094b166ce) T56))) (E 0x114bd53a192c1d1f39a1dc225b0))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T58 : B 13 1387178 :=
  (q (C 0x79cdb136) (q (D 0x1fcb237) (q (u (u (q C (u (u (u (J 0xa67d48ee8a71bc4d2943cd151c7d7ff9d19683f13ddee7eced57af1438c3aa9f23fab55625bb739252c5fb4b58e40ef0cda780a3ddc48efbdc52e87c6a0912db4e1d6edd08b09a8d14223a9ed93c54bb69efff437dbc159a2778c9bda4c404017079427aa320c8471f756a12e458f9d91f47f73bd1f205efdeccf7534db99658baba5da605533de5ae8f1f07ba) (J 0x16dff5b4f023501591ceadf1383c05f907fb349bfadddf2e72b44dcc4899cbc5496468d16aa93463ae9dd794f7218266a8ecff8243cbd7510693e3444d98243a42d17b5d165f1dbcbb3ec6158e70781efb42e893750088c603000277065984afb8a9306bdfc09e4d6337d21e6b713f7c1e25460e30a622ff9c516a2a47e07aca2eaea980a3d00dc840741)) (J 0x43ea1b51ff752184182e368bc0f7385848bdc74dcdc3122103e2f8051efad138428b6d1f29e1c5d7d8471f145bdd76497964dbb0336ca25198f3c6a1a80db30da421408456bf90bfadd05b4603b4c5392cb8a2466cd689bf320939e0562b8241031c7808bedcc17696858ccddde5110beaf057dc97da30fcad42a6be7893b17af696c4b1c8ae45cb059e3181446209cac6ef814840b95401f67145d66405b4564b5fbc092328df23a376ed59cf87af45453b0494a7a386ec4b46b4580f0af0e3df88b714b9806a6e48a3)) (J 0x2f9f9652ed7c581d1030ecf6541710be686bf66a7d06469980b1bcaf47cb77781a141874702135f6a29e4855b79770e43528431e88a02e73cf90ed951221522389637f87e10497939660aa1dfc51400bcbb33db32057a6d0adad081b36eb)) C C) (q (H 0x83514b51088aa7aedb49f54792aa8c1407e273952e4edc4f872c0623531000012e08e5f780bd7b91ba8dcae8e00ca55) C C (J 0x40197d2163d1789b3d5361f8a650beac0a9defe44e81b3502490a4ff7e38e3e74ce65d12e987f2ef34c8767761cc31a6de443f39e62477a0223923e0270c1884b960332d3fb6d690eed3d8a67e17ff2740fa08bad5e3bc994d5e78722d5f31e90ab0dd5497753a5296044826b039fc7ae281313aaed8b3e1355ebc1c86f7c0bfcb260ceede22968760c4b4f9c32500cddfb661e511a100c090824bc04e4b8c07327ff53958809e7c4db4f89d5a5ada0ca7526c15deed7c2dea867847de44aaab3b0c0e0d075235831173aa6532b7eea41ef13cc9a898c2381659d060fe5b8a00817b8e0470e1f5f9b50ed7263e5))) C) C (C 2310) (H 0xb078e462d834d07e651cca368cc50c6815e72129b990f9ea209192add32976182afaab65fd)) (C 0x3c4c4) (K 0x600a1e16d9af6128004291abbfb79bbb3e30628269b8f2532904fa2fc6bbb0cac21d279660266e01a4e52051097fb1f047da2df4fba32b37ba14caee0af0db1974de18e7c215428e55175287cbff108e48c40fbce85d45c18e571e07afd219954dec6e425dbcde3fe889879e83b06a7a0f6e1ca04f54dd04660fcd2ffde4ef0ed636e251bcb2b9095989885ff4ecee8bb915a745285369ad1979f064ef78ef69fe19955cec61f487b5ade984f4f4efaa8c1ee9ad65d7199d1aaa8255ddf1184f26d2683295115684a8240e58253ed708c16c7bf29594ac06f2ab4d627c123765771d1831ca036c40758736eb15df120ce259d0e2551f1366a36a56f3)) (C 0x5568ed) (q (C 2293) (C 0x7c854c) (C 2293) (q (E 0xbd0bb173) C (u C (u (H 0x2d869f6e0bb2fcd986716250780536dd30fc8d623f78386c195f66a51ad) (q (E 0xa2c03e5c3) C C (u (F 0x1aa4d929a3226b58f7632) (u (J 0x3dae96a2c3fdeacbd0d83ab4d3672f49758fcfba889ce8651208d8178ea4031cd68ab86d4588d8975c5927e1661f383a7147b529ce9722768c3c407a8ab98e4953d2f335c02135aac1e549f491e73c822588d5926434d86de746845a2b19bdf8bb2f04bab94198cfef68149d118b89804e2744a121378ba9a18d461aba7d08c1223c9e984000e6a2893e9918c8f0260e7e10f79ae8864b4e6a59292e46ce5d44231dd0cacedefed3f090c881bcf1ec1432b0347ffbbc4595d9e828f4b852cfef5fc99575e3d543895b9db643ec4f6b76e02f5c437d5bc6fbc24b0f56be6f508a590a01c8f8b8a3a3d6ac505a25328) (J 0xdec48d678f2f1b91e1e443beca220038d5f36669ceb4ef31b4a0bac4a1351eea97eb71d9c97f252f80d7c6a95cd5b726e154213c8aa5ab1e72bbf359d)))))) (C 2310))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T59 : B 6 84 :=
  (q (u T55 (u (F 0x73e37d23ad5e250d1b42be4b320be9b3623476903fa3f8dbc86a41e33a8de2c632ffb1eaa1a947fb33365ebd4f7e725c28685bd005c) (q (u (q (u (q (C 0x1ffb24d) (q (C 46201) (q (G 0xc5ef8d92487b895b3ea9cc9d01d691aeeadf3d0e8b8be974fae2f4f40b983738ffe82c661fac9fad4f199a57e4f9b99b53f2b4371615ae88f905beb76bfaedd2673814a4c7758ad624657482d7fc28119e72bc93337f24b2deb40d8f890af93869c289a7cf99a60e1b91396f5db7101b5049a0468071f9812f8a186b6c494d91ed793216b45218e4da81d671da99d8802f75180a9e9bb4aa8d1f3d0f2cfc113506b946b47d177ae247f84ae49098ac577a65c084bcd5f581151c1ab16b82210119a7f74e37e0a3) C (G 0xb7d6e0ed94ecb8bc16cb1d4d324972b9d7af3f45f873c2ca94e57c9bf468fa7983365006f8bde9a5a93c7364cae6276a2029102bef43d30c452a4b3ca4c20a5706ec8200fb65ab32e11467ee1f15c0f44ff0232bd2bbc4955973912e37e020f81ebeadf707c8d1c96ed166620d31408a) (C 2310)) (C 46201) (C 29139)) (C 8122) (q (C 2293) (D 0x2cb6b0e4) (C 46201) (q (G 0x1d306ea8e96967ea3d9448443e8b4aac2ac11da70f764a22245e3e4c19b460f4bf8fdcdfc3e0c62ee0d8330c5e5153fe3b43b307449d77ac5c0e8c8dbe65d02aba293a9c20bb66c69bce28ded3d43ca309b2197f351fd6ade1bedb20820aaed1c9eef03037711a4fcfdb33542a9857d54af0aaf78f21c527915ae47844217e695218ef7bb0b9f7eb81c44c40d0d3af6c54c84b306b0f4697ae898081f887a577f5573d712b6c996a9422e968ddaa92120bf0acd818666e89d4b34b382de50f406f19ead9a0a2c94e9d042cedd904c8668e40c3de239444d63277f54868b68baf7c66c5567c13c8a33c78d917e4b2d21a0a9e06def01fcebe8382754b227db3bb2438680636a6995131a5) C (G 0x1a1fbb617968c41929c1d5e2e93e0d5d82f746f28eac7f27813213075c4b44e170536a2908e4ccc452918b58526b3aafba80bf90cbcec9b2bacfc59a01435f7bf862acace594d699b99db8bbbf1b35a9c231956a5069ada490995b0f09261f00ac56741f7d77349a252c62bc2dfd39cfdd244b855dedfd4b4fc32a624763e76ad0c8fce84fe7e7133) (C 2310)))) C) A (G 0x43fc2c9b930503b0026d440d2902912a2c6bba2eda4927efa1611fab20f2012fb4db048497c0d2fb5f9e9c7773a36c801c3461a0e8ef2447e23e535d066a3f81cacdc57e4920386773f552aed333d81107ed1cfc216413bfee3d491e2e1e1b6ebe50a76c679b0e2120fc8dfb795655f6424857390dcba54f92ace4d821a5ab4b3509b030547e6) (C 0x686c975c)) A) A (u A T57) (D 0x279cd8859bd)))) A (u (F 0x228ea57aec92a5faaf6ab0dba3ad9f843ac888440910c648bbf2c8f0556e23) (u (J 0x18ab94c3eead64d239abeeb337d661e70727cd98534508546144073f99c5db5817710bf8f1b06bc8c7f90c762d44426d86e9440aac0a3e0fb3d) (q (F 0x386fccdc9d789dd3179cc84751341) A (u A (q (F 0xe199ef72efde8aea1786a48b2065bca30209) A (u C T58) (D 0x20a2b0f247c9033))) (C 0xa690dddee)))) A)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T60 : B 11 88746 :=
  (q (u (q (C 0x5568ed) (q (C 2293) (q (u (u (G 0xb1ca5bd79d421f6927e9eb5648e52e3a92e0cfa69e961bfdaafdef73cd92105fd1ec992dcf65c3d7458bb9860bb29fde10a8f8ed4429a0b94c02d9940c9e9191ae303eab136e4476efc759868583385b45b96f333a9b34da3e3e32ce6c6bff975ea258a222e1e347cc5f07545f1a626e4b40f62ce1ca7070e3de5d2021d7bac75091804ab34184953f5857d8bf92c357b3ae0353f278be0a463042ed76c59a3405a2212659fb13aada82618a0c419d9afe97f80bbf9a4f7f87ff1522702215ffe5ee2a58680daf9cbca61b8f64c149bbe8e7df6db6ed0b250380356887ac470e4aeb245707) (G 0x1b699dbec64f76446b42cb27842e3e6e08b635ad6c1d412adaa3a0ff71279761478470d2b5a9fc4c17db893e74ea1dbec23174da2fe74fef167ab5295167268c494d3dc702ab1200ba8703832d3693aa7ca3f57a42a2289dd8dfa20455084c0bd0758b84dd91bfdeaa0f357ddaafa400f499cda86bb61c68ebbc57fec3e90b48c30c3d6a05162db51e418eb9c926f1cacd8e26c708e32e8015a8a0591b62a68c8fb6ce788b0cef27447b367d5bb4e438b69dc69be40f7799050cf246ab333e4d1ade9fe4ecd73334fb536391573276e8a4dd796b93838f276a949f69bbcb0e446e16893dabca063ec8442824)) C) C (I 0x73102754958cd98b86aed3a834d053ab3ab3889e747e13c83099284390a4770ff04124d8fa50c5281e2aa4fa14a66597309d2e0603c36b6ff6aab438b7e4d3c3010d2b3ba3b355f686e429651455ec12b0282e3f33bd10ac4999600402b9ac4c48fb6538dfdea4d1febe9add43215e8cfa1c1cbd694c87cbb86641f89eda4b8ad62d8b96c5e088370e1172992a4ccd652a0bd4b6dbc028ddb0a201505524afe452b5f149f5f9af37ee4f911185c11ad96bd5af71c637ae638ee8de792cd8b671583052663491b64cd5855ceeadfdd549fbf74ad9482066f4b2e18ac9ef2fc94bba609c7f788b4e6149cc01d530a03bc42f8b50532c4d0a7443b3bad2f31469b44df4b1a4ae933e34a5f5043a) (C 2310)) (C 2293) (G 0xec71cda98c2a29eea2db24e8ffe1ecba9d0ae5f1a14f1442160acc8683f10163619cfc91e91b349dcbb30eb23c3fae6707c61ad865e66260d6bee950a42881b2c53a545728a1fbc90fdb95ffb49419be32adb781d80f2de8c2cadb8a3d7bf8a502bfe0cbd5d45e7a7182010be30df398ce54e59b3fc7b34dea4a5bf8f515f911298f31f656f6dcd79f6d66aa67759f9c6c86763428032b7e787d59983506516ef9b7dc9d27e5e1070a4d1bdf9cbf17f00a616c620c99fc1c0c01284cfee5a802d36e24b577b4f170001969321e9ec4bb248863c55ae3fbf54a04df4990dbc850e7223e1f6a52f)) (C 8122) (G 0x1a3411f4bb5d97263e6f7d6d1ba16bf8d623624d7f47a56f36f114c7a091e6575d68250fe1385d2ba51c917bce218e24c1414e9931cffefba0049c989f3abb7427763af946c19ff7780b260a39546fcd21173b572bb04a26b946471a83189509d4193df2bd8f2ecdea3b6ca9b61ac149aff9709169575)) C) A (u C (q (C 0x5568ed) (F 0x272e09be1746994c8c0b5d16081bd11e34c54b3ccb8028e65c34205818850f1b7aef9e6bc4416ce039f29f27e364ee490c4bdbab56b5efd936108ec7d1c95c92640826279678bcc09e558c919969d133d74e115d708b5a0acb2d242a59a962517ac7c2a29a1fbb17a2047ae9b06fbd75880c8a9f5f5102310939bdf00cab29e5d7e3788e454cf581069b13274d49b7e5017b84400c4394198680160fa58ece4d93bc4c12db3e328ff7299e04eb5b409f771dc58618439151c8c1774a2826) (C 0x5568ed) (q (C 2293) (F 0x4e5ad26a7b4409770cde51980046f77af583df07308d37e1ae615c97b902dd39e354cfef32835b21ba58ef0789b086ba7d0034fd83f8891cab003bdc7042e85193bbe66e225737b4ee16e1ce230181899daf7c03596fa25874f5c6) (C 2293) (G 0x12f53aba6509ebaa40c5aecbfccad7e19d72415b894d8c47e632313609a5b95beb371cd23a0e6a21cb4a4e2a7dc2eda42eb43a20a3f25194760ac6e74200f67d9baa2be513b8f34586ebc14d49ab9438a09350645e20228bcab0cb0d331809a0938f0c2c6297bf7122908d9180e0844611b3c03e53c8082332cae42e9410db0095b0d5320e7993621d049cfcf1dca5e61d17a38d9166517db6dffc438559323b7a6d9f63a68b1749a43d8b21ab0a7e5190563293bdcb5b688721ab6a8a1509bdc2a7c1ad7c259e313c392bf20680f44959b91ac9c341f895acfd7388b05fb59f61c788da8d9ab816471b1cef900e8d0e4fcefa3b380961fef75ca82abd1b618ac675a63b71858ae18c32a79622334cd7e2315f605c1407737bf)))) (A 3161))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T61 : B 52 455594033129403386101053807264 :=
  (q (u (q (N 0x78ed2270) (u (u (q (u (q (T 0xe3173f92f581c365773f7a6bad627bac0ddbf8e80a5ea292011cfc96ab2480569e01e6695218058e96069) (N 4720) M (U 0x1958bbfec90e9e2d39b334ecdbd8ff70c9ee21fb928cb13411ce2fc8f6234dd0395a51e15becb0709d4c747061719a840f94ebda29570a00746010320fd39e2e95870f6)) M) M (M 2251) (M 2251)) (M 0x27e7f)) (u (M 2215) (q (u (q M M (u (u (N 0xf9f9e719) (u (N 2344) (u (N 2415) (u (q O O (q O (q (O 1341) (O 1341) (T 0x387c0eb79fbfce54daba0842c28e15373a904e1c4f3a043) (q (T 0x68582f71ad68e43c3fe7886cce4df3ed3f9d058e8689d2792f37fc9a777f1220daf253f1a3a7bd73beb4f4c32833b49506eb1d60816222d0851ecbf42bbcaec274cf) (U 0x666c053baa70c7a699f7b22dce7d7c7f190) (P 1785) (P 4034))) O O) O) (O 2113))))) N) M) M) M (M 2251) (P 0xbfe8aa612ca)))) (L 1408) (L 1408)) L) L L (U 0x6fe6a3b8fc6b12772282447bf159ac8fbe0abc72275c4f7241bf11b9d968091a7ca3a23cb2daf1f7d6f24355db83a862223234851d052574f8567ba6732cb0c546d07107c279b864f7))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T62 : B 25 25290549273105 :=
  (q (q (u (u (u (q (u (u (u (G 3888) (q (G 932) (G 932) (G 932) (q (G 1497) G (u H (u (u (u (J 0x1105d3a5) (u I (u (I 3189) (u I (u (q (P 0x886310ddeec4a174104ce4ca238d88ba6fd1462cd64469d7f242610ce6c418de2789763149e315729e4451f775a6b34c7b71c93a3e24dcb83cf27589b0b24a18e2a545b86f02cf662a875c39fa98d71a56afad6b384b3d37169919e1d086) (q J (u J (q J J (q (L 0x2ac81192) (K 1431) (u (K 2220) (u (u T61 (K 3975)) (T 0x294f16ceb90fcc05e68e59f54756224594b4494226f95da0251629a704fb5ddfff9d96d206eeede1f8053104326b911dfc02d5db32bdd3e791c28437fdb2645c23d))) (U 0x331252770b14239f7e0651ecda638838773a2b6e9ec3878c849108e89078a9853367acbc97fcae4e1c884df1b565da72f5bc4bd7eac4a9b7188b5edc8bf0f699a994a8a47ca19d92f26c0427d9a3766ccd741736ab0750f)) (S 0x3ed2a340ad14ffcf911d07af1558e579c218ffd43e3f206dd823a808520b9fc04122bb3980c20b28ad6ddb6f7a6f69e0ae5c6b3ad7fe52e4f057033b645def46efcc9f39ad24bf73fb69c63319c))) J J) (J 1339) (J 1339)) (N 0x3ea755cbf9d9d32f46f827e05774d6894a581f98049)))))) (H 1798)) (H 2425))) (L 0x14bfc137cead0d62cbeb835c2a889b493)))) (G 2083)) F) F F (L 0x547fb47ae6bf67343c1acbc828fd7c45c6ecb6508)) (F 3016)) F) (E 2844)) (E 1458) (E 8190) (H 0x75763c0d18724f)) (L 0x14f5e1d1a4828aef225c1433bf481c44275fa8339) (N 0xd01883f7a154a05efe11ebea8e741100b4fa6fcf30df3c8e919fc974dbb73f06fc7a1c3930139ed0d4990552cfbc5205356660db22b401bc7ba12749a) (K 0x761d59db7a9388cc9d1571e282f5f57a440ee3463813dd984265b))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T63 : B 14 6203393 :=
  (q (K 0x160d3718d2e6157c8089e0a134fa13a6f224902bb42b280d520777d64a5938d27da871d0cc87702109a275795c8a707ec0cd3acff68948795c1d8b549d43a390f633c1b2bc0ab0e1fcc68885dd63f3038d31eac34a41daf55c71f424e3a473b267aa31c92ac928ac9277b32e7de8b277d61310a5c66a09c4455fec794b8761ed2d21c10be6a8bfb3aa880e2f3add3e4fa57313317c5b87f83d01fe5f0bd7300344) (q (u (u (q C (u (I 0x483f67bfefe3089eaaa9c5817b42bf4ec8207fdc004ca939f5418b8c3ebe78e2e645a34874129c9b9a148470250ecf3112f201b648dc92781c0c7b5d4bbb67bac2778528c9c7ca56046479e722b813c0e917d7e59f805b1b9e3b405d9101d8c68befd027a920703f9d4799c41897dbdea1b98d34c5acedeff8da4181216ee3e71aa43fc5b1b4149a9e619c2ddda652eecd8e572ca88429730f58ef9b2b91fee3b2013e1f8c08839597ef73d5530e9684) (u (H 0x4afcd7c7f094b2857d929c61e042c120024b6a13789b6fea3855d4e473447280459180113f87ac908cbfe0e12125da533a8f0e24b84e18b7969dde46b5cf1a5c8d753587bda9409e6a512) (J 0x13cd53c85208f04df99106e9fe39b46f590a991ba0705921b794d03c164b80d610f54317451be13575d0ee6ca5ace58516161ac4efb39569e387f21010f982119f34cf97c574b20d73863ea156339563d391355e40df8ff6ffd9b1760595b78e0f80a4b9081d255dfbde64afe36592d01b19f2770d3f2810307d048bcbd6b6e00674f00447e7d54fb94202df76c7669d6b89de42808e7e54615bd0c65026b81c697eab2bafd47cdac9ba137ba3f6300e2272dface0c7f9952aee6f4c3641729d31cc48a7bfb5b003dace8c74f6db63b3bc46841c69110e63cbebb1635b69c8a283ba54697ba))) C C) (C 3074)) C) C (G 0x237772407b13f84d7a037b11cecd8513d0fea38b5bf872a9) (D 0x247959c)) (D 0x481b537) (q (G 0x5cd6eef1913fbc908c1b08de737686c7ded232b83ea6bde8528f1e97a16bcf46b653485f23ad) C (u C (u (C 16839) (q (L 0xdbe71bfc79184957d0577c672ef9eeabb74eabd5019ecc1a0f75051789fd1ca6b66144f5068626beda5b0abf4185f19dcf346339e7a90c3f54fa09d670de5abf1659d310ad74149) C C (u (I 0x48f64ad351dd79c903fc0c0f32f1931c627ac529f32fea072b7475b7d4905ba98409c118b8ce0345a921f1b07b4244b09ffdd5c5d249b155dab9991a7013b8890160d5254eba450b0c24ba28685b32a176f57b8ec5ff39e4a00b2d697d0e6a8166af460676e267b545e7f33a584f53f3f33c8721e372da9415eede14c04ac4616cdbbbcf4d09220a4e1c7a83ed820865feb57f310ca08b9200e1875ee8120b0d3a2ba8bee1931c70956841cf509e476a65c99be9b9762bc2ee80da672b20a67c8174dbc3305195ef7e2d80e08020fb59e6df2a13e573499b86b16310438b217199d0ed1f56517) (H 0x743d7c3f6aac951a94f57b3f799fe9eeffccd1b470680821a01ab53a0102a8b60a339bdfa117453f733571ab45c5d89008401289900f1d85ed829fbb2cb24a26d47092995dde2fb4e6d992569801e1aba8e4e6f5423d2d779e05ef8df78f893cfb087fd7376e859718436485c4073a8aa70daeeb20e77afbbc90680317d896e234d28c760ec6219075e3dcd94479c54a41f3a91ea40765de83cf1bafce1b166b072ad86919ef23f3508c578100f9))))) (I 0x6f8633ea4dd921597b764d4e5208e30552121dfc984c708dd37ecff39d32da722a72faba02c8735556a35ff89d8a4f0392dc638ec7a84529bde2318f019d984e)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T64 : B 9 6058 :=
  (q (u (q (u (q (D 0x3ad236e7805b) T63 (C 2446) (C 2446)) C) A (A 3161) (D 0x4659c98704044)) A) A (u A (q (C 0x76f6029867) A (H 0x563b6e28f0b4bdd594523fa7d3e3791add83fff99de318970818bc3254ebe2a84b516028a66e850e784f080a06d99f8fd2833b10647b4e9682d99e411a935768d976b3498c65d86f66944b8bc4e762f2b956f4ad717ec26600857e343e8af3d4e9cf507f07a8db491be1c4ce7e400919b40f4bb738d2f9921babc97717b05ac80dad8205da9625b6d419ca1a4a815801ede817935c19868bc9c8f7b7770b5a300176f9623e1503d99f373af8074e97da886e77bb001fbce87c6bda80a781ba6f998f768d0cb15d8d16fa38410d22183beac426fdabecdfdcb0b593e6ee30d4d0e2ab059b3e1ca582d6526c77c4dc2c907e44db8395308dc546fd119502602dd04d411d34c827354ef4ea56b2868edb147dd46e5261bc84d706888fd188a869bbe997366000a1122fb9e8e5) (E 0x20b44ea552aaae2597f5f15abd))) (u (q (G 0x87a249577aa4778288ade352012ac191828e64d6c4dd61285) A (u C (q (N 0x9f32bed9d65aa6cc18508ef9ae8bc2bcda3afe1bf53aff7d6bc5498154bd5a32afaabc4269c099465b0d059b7879c2859320684ae91d705169208ce64157e54421bfa32546797c8dc8c308db8d41077eec0efe1e4210f306f008a36ba19da0116f1ad3b8d801cb5b5e9b70b090796b9c992a811bca183300708d11e5351271b3a6a2212c98bbb61385b73859d4d5ec26622c91a07f3bc8bcb16df85c2e6287acfc2b9801f660eba723b99eccc83840) (K 0xc560c458d54d9614e7377f8a581b15fc6fca94cbe4b6c2ec2f4362cf95bcf0a1adeafaba2c8fa91b836c037b4eed9f6397a2c5f219d71d62fc8d807edf6265740ce32a8a5438a1229b1c3d6429b54f138e46fbcb9082a63a0c80e4359cef0704e28da7882da5b3c42a4c3592c16d5bcb0b6714847e5b56adf4bb) (F 0x1d6bcf20472728282dd049b037815a) (q (H 0x1f17937961aa0894b8711b6d3049f2ab3297037e0d65e4e07af9171975e5b01db601751f258) (G 0x1e3340ffa5305e44182) (E 0x76c173a01b) (q (C 5632) (C 5632) C (u C (u (P 0x197e19864dcd291824d8843935b3d0b9cf3a3f50e29d0ef00f379353aa3d84d69f1ce67bef4b5ea1ca7b99a5d04b1766f45f22a453f618c321b28a47f10c1d55ef9df6076cf3afa1f8fa4eee454c0794a4812925a883fa3513dc2ff72509d0c72916c53065083aa18ede7937b1beea42cb3d21b899b1fb5f5073eeebc5310373edbfb5c8bbd4196916653068126443b724420d4db0bdb0cecc94c3720f3d8b1f80ac02dea612142996) (O 0x1d754c394cfd641499978cdf53e8770cde8e6382c8449d31f808a0b4e8ba12b37c3277439250130599b83bb291489deefcb6930ad58c2199f9a55577a1a0bf7a551ca2a50af9fa4e1f401cd4b1b003e5a3f4f5992c3ef09634f65a7d516fbbb9b7db513025d3dd7101696b0f96a40b05210c05a9132ba1e0ff2a18a8ba7214c))))))) (G 0xe73d17e773445fe8c00131cc4db813e203008c0c78d1329d8446187ddc5a91aa165a93ea08406dbac0128b7)) A))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T65 : B 4 5 :=
  (q (q (q T9 (G 0xade21cc7ba23d622a6cb13f99994b948cdd991e65a1bc9f4b044b7be23e626aee73055cc0e738d82edd57ec73e5780e3bedc43b7ca7ec7b242243f8b23b4914dc2e01a2579ebf5189cb16c1bd2cd7e044ce133818d6bf6916fd1db42e86cb74b88e3f04b9b51a7dbad776534cd329adf4b756944b62c43db2b3ca95b5cd542323b32ef80799339b9451a) A (H 0x29971e949f0268c41a9ed85a6e77b530b8219378697db131f9dda1f8702ac07b78b13d849fb53d17bae8217a8a6975a15082fbbe135c17630c)) (C 0x1161c533104) (q (u (u (q (u (q A (u C T11) A A) A) A (C 0xdeffc5066) (E 0x664826288eae14b090d2960eb25418e2cb959a24c)) (G 0x9b4acf64b9ac3e2f46c2)) (E 0x33742b3cf4db64b1f95490e6341c39e84d65bac85)) A (u (E 0x716d7d5de369f5ac3282688f77a518cc8ae7a0f716c8dfb64506d913698d6bff8e35aeeee030ce39d306f13714976d1faf8c4111b4ed6013410) (u (H 0x7cd9f81585dd531c3953c71e2ead9346a1824d7bfa4f2f794cb0701d60862e8090978b5bb24ad56af231b73fc473ec54bcb8418c97b1a1cdac23cdd6bb52253dddedaed35045a61308c644ec7be24422fe5d3001800f101d6d61d263b8e153026e6e8e7f917b81bfd83bd9e697b3bea47e8e4c089f9f7d4534ceeb3e59c75b5e892e63c40eb276a2ed30727d19e2c6e37453957314) (q (F 0x1447a13b8d462080c7eba2180914411eac79b6502c3a49d5e28a310bcc550ebe54855c6442b6be0f5962db331a39c218c6eca43) A (u A (q (G 0x8552ea241873a3497c4097735960b694143f4efcf898a0c1ad1c48713ec1ac2c121712715d54eb17d71d5cead4786111ee6ac5f3f5410344b2a95e866c113650b5e0e39d14820b53a6157abe30d664c508ae8b7a02c87aa32d6c65ee487c2a09038dfdefc11ae6ac) A (H 0x17025aa9868ab0b6375128b0d5b52198a4cf328ba16967b35611e589c278e99a4d8c379d034826932d4094d512cd7e7a20d8dc) (u T46 C))) (K 0x20f4217f2eebec07f0558b6d67ca543e776a70f7e148e147d90d6c183f4464312eed575068e221076979023e93b192787564a8c070398613fb1d85e8269a1b5b4cfffcd42406eef0f5342a920c492f524458bc8db1d65450c755779df66a9b65bc7bde2064c2d330afef4dedc0d803df2ba0a3d7c0f9e6e1a82fb208571945c67fa873922237a6111124848431028dd)))) (E 0x26f3f44605aa3b84e2fca5bd75a907993b2319ddea27a6a89487f0a7ae6ac0c19)) (I 0x95a10e1b3598527d037d7fd82e66f71bfc434578b7f3cbd3bfc3eddc24f01949f02508b89b3351ffc32363cf728139ba3262f6dd30fe16cd3a4d49900ae4edb062842fd4d259fc990ecd0502f34def0946ca1b09bad2da51d44a7dc8afef16de31f83cd5eb99adecf32869d2b3061d050d372f5059c86dab89f5157c99e3929d09f83f03e13af494ad73851f0167cb5273c602725f519bce44)) (q T59 (q (u (G 0x242cd3d2510a32bb23691e906bdae83b2782d7179099551ac59c42dc374d008a723954cd08c8889fbca0f5dee4a5c278d0df4f1053dfd0dd5ffa3f1c5cbd761eaf1be3069bd60078f0c90fed733c514fb1615e38d24137db104f47ce25ebc41f0b4a0accc) (L 0x1f13cae843150c5eb020c1ce6f5bef3ddde92cff9484d7bd4978824481b279dbd7cf3aaed6ac74aaa9aac918eec477fd5776594eb335949f2278bac54708674f33fd5841634d3ff8504e7f120be2e38f664cd1d6a8bbdf47f974ad4bc662cbae33b213b1c1609e75e162b6b1a7226804728a15d9877f9d235279d7ecda879293344d8e4a9b7b2bd1bb36b185120c6c4c3c3bf827cf4a2bac11b27db077aefea9a2e6268c79d9954707eb5ccd294632fd8f49c4298654d9b4a0bc08c56c8b4e566d3e150b32ffc0152410ef27c5df63bea241e1ed05bdd0e55d406663087effc1432b0b620aecaa073a23a21676fb9330ed116a3afe9fc6509d)) (F 0x1900700008b30734d6404592425c12ae119f0afde46f3b6bce89fe80cf65b83f) A (C 0xd146f1b3effbc8a8)) (q A A (u (E 0x9f425ccb4b8bbadd8fc8325f4241b8f7ac236c6b5e16e3cd893ec1c209b84d98c628169a790de58f3df18dfb253248d886b50ad1099d1e4ed46fc7a8) (u (F 0x9eadb202b12ab8107b7704c2fe8ea8a34e8cb9f5c4f03d01e2b8dd42abea994b3231ce2c51d054cc13805689af70f59addebe2c62e3cdff460521406f0887df408d7980235bc00446d0b68daa22d4dc435632e6a14682f9ffc0f20cc1232d14406d1c1f510b32828ee9a1ad3491ef7a4c7ee0580dca2aff0296022cdaf4a20b07188433333124247ad92a00671cbf30fa6ec8bcae56fbe64b2fa8e469b6dd3592360a040548cb0c9b8c2eb8b328c48f6661272fda46a8658f0f6cc0ab3cf0382b56fc4d3aed591a7df461f68b588da3b7eea77c1e7f302ad0b299378e0fb83d5bfb74d6befc29863056f8d7120c4e90d6329c40696edb83583f385de6715) (q (F 0x1014c7067cca7d5c759a2f4a0abdad0b5ba3d3acdfd69a601e33e9562799e949e3b20adec2d3c6c54d216014449582013742ebd6c6c49da222112cb9d81324543e1d92eafd91ed5b607ce5b23698f1e843a726aeaaefb781460c59832ab70c5d602b79f7504) A (u A T60) (A 2654)))) A) (H 0x184d46689fb28d13daad4717e1e067e8dd6ef20c7ffbd1037a450a8026732b8f56317cd9a8f127d66b4583bf94962ec2f46ac605f0498c191e5e747bafc359fa79a74306ed3a8308455db8383a4f3a5dd6d3efbed0de8a74f313ca632d42f2853cf7ddf97d05b7237e21bb1dd49f4f9651c5cc92a855e4406ccd1c95fa6c2f37819eaa9d7b208b09b6968552cb64e81a96215870bddf8d96ce527b)) A (q (q (u (u (q A (u A (q (G 0x45173843d4d55f489ce636488bcc7f1832d9434091db783) A (u C (q (q (O 0xad3ffe9379c86b4bf5b26a57f79064fbc4367843b15ff6624cf64cb4f297eb295a8e7f7bca28fefea7e5e2973748262ab9d0df34e80c43ede2800add90bce52d1fc2f47143c1154f17731ddd4c05b6099ec824461dcc317adf82a73ca8c602217642897325) (C 0x87ca26bb) (C 0xc8d9586) (q (G 0x3083d8c4666298427ef8a77a87a8649b) (u (u (C 3074) (q C C (u (u (D 2690) (u (q D (u (q (J 0x1e25c4a86c5781f5cdf1c12b41a5113c5bd599c1c43d316) T62 (E 1828) (E 1828)) (H 0x9031abd438b679a4c98cd)) D D) (E 0x24471a33))) (C 2832)) C)) C) C (E 0xa2d43c6f1ab9159))) (H 0x142a378f7c31a12509ed71eafe01a56bfc9feaadca3aab5a7b0a42a297867935f0d3) (K 0x2845f749f8678b21c32957d22dc2f36e8929b2eabe3f37c90f5a4f076498f766712449bbe026095694b19f7bfb9118fef4cf188cc283c9b6ddf410be74595554ad853) (K 0x481afafffe8942805969dff4644563b26945220a0ad8d0aec900b2544020c887460e53fdb6805f25117bbe0540aa8ca5b2d220f05387c5bf24c56ea44e764db26cb9bfccbbcaba05a63657a37fff8aa0240bd888e0e3b26c668ab6bac80977d8d9a374440d1842ff0663bb9f06564a575170d9095b7fb59424847b2580f858b4cf1252d6a92146c454997c3eaf286349d94f51dbc0649c047dc0d77414cdbecae9bdb1e5f39cfa9c40c2f77489a791f0d1b5d29bf56fc6bd7c5b88e55e90d2))) (J 0x52ea20338d635530f22a3b6c91bf94176d7234e92996874d80379cbdf08b3cb54af25583b0112a7f0892986b01cec6bb228761a0e5387dbbfba8c1f60cfbc5308fb19c8dc))) A A) (C 0x164267f0b)) A) A (L 0x6b138cd8df2d1beb06b35554ac20cd31ef36aa105f36592e08f6f6d8aa322dc67416058727411e47fe4e598d62fee6090385522c6a585c8ca8e2eaa1bd3821475ea01803501d0bd67539d6f52d963c8e8b7d6691ea7bfc241adb711d4f215a14c546b8e235082a3c78eda0c946eb3df786576182f02a533b3c2842750254669bf23d1514d26b48e08d9944c5f2b076b9c8bcd5c553d75e06acee70c9de01ab964edc0bb46e) (D 0x1c0d4ddd256)) A (q A A (u (C 0x34cd5786fa5831) (u (E 0x4ae21ba3e31efa0272bced366e13341891) T64)) A) (G 0x20fd8438a2b701639aa03c888eb89225f9f5db2c8cc07841490aa978ea9f6961c88ed39e2f72698ad7d61da6090248c31422f6ba31374e429138a9f9fc230ba5d95b20b5b5442f5aca1b0abc21d6c72c0ecf22323d35172ec0c87776cee9e376598b8e802f826fd42340c8cfa0a07340e7f0)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T66 : B 15 33161221 :=
  (q (u (u (q C (u (J 0x4d995d2295097e4760c314ab94003f6be142cfb95a764f5cfec32dcf9af47fab1f63e193e6692f608f8df55af1886e1487e87064af9ded57da52fe4cbd102c823c7c2921543585fc95fcebe22b182bf3b549146e0c2a4b8363b742b8c62817b3a59f3b0ad0800fd6ad2fe621a59c52488f3a0f6d6d3b9f37e3acb39479d157a912c12a5127a5f9a2cb5ba4ef2eb6f670d2a0d95ca3091f19b3e5c3ec4c6c1ac61496a288609e0727e145710cfe17908e6eac2d1c9e95bbd3e36b4576803b5f65a096d94166bcc34319b54caea2fc58240cd00fef5273adfb710a0e395101c62165d7f265d6) (H 0x5bb5fc124a096dc3c11f4a7c026b77a95cd5023be68508f3060d7021d4a370eb74303fe4f620396e3c0cb361ab42b153ac6880bcb2fab42482a8ff03fc82437ffc9b74660ec42114417788476b8fb1131e499e1059088ab45ba3d0893a44543616196f01ec2ac1937bb260224fd47fc)) C C) (J 0x3a3af5013bdc6ce8e9d4c1199efa0a2aee0c25fbfd42c1522192b1eef0c1a60636eade5fe11cb0a4992d5ed0451bfbd83e85347967dd47fd50697c05155140d0a7b39603127cf5fc8ab9379eeda04443860caa90b9c2981ea2ba4eb624f7d839b0fa4fd1a57dcb95c11d357fff45ba4ef023af627524b4de01da249b0134eb921aae3ba34ddc7bae3c7aac40b33a065e56c29d385f9026416838d453d7aeb5b97a782f22e2935de95c8b91574014fcac990a33ae34b4e6abee09d214da94077f493c476125b8c4b1e7ff53637d63d9ed2c6676a4322ad184c3fc2c16bbf591e06df4094e6454fd596a51e31f2b152c8a59a4d0db68b49fbefb890fdd3df19757b75839bb3e914d02804762e8a0e582d3ca898ba4c73bdecc81c882f)) C) C (u C (u (G 0x255d82f4c6227a58ff5fccbe73a4481e03bea3f8c9d508c7b746be894fc9deeaffcbd2c673fe55bbccbdee03c99d9ce92434dc40560002561ca5661a15aa3060f39e5f49fbc6628aab173117c2fb3c0e8d7d00f89b1cbfcde732db8b6b8906cde9d3208f2c46e6be9f6e7294c4d13f1203756730f1a9a669cdef8b8fa8a749ed8eae64f6d5c1d2eed1c7f9632833e8a64599b5f110c20e3e451b7d13e222a4f4dfd847eea9799e1fde999e76afad068d) (q (E 0xabb131092ab10676) C C (u (u (u (H 0x29942069f9db34095202a2ca841b087b32954f274be195146700512663ba5165a2bd2b79577bc013b8580e7268301a2df2791e45da2df0c590011651186b9f1b786a109f4ae7cb8418daeb67c8428681938fff39c775b7e17be6912c08e264eddceae8b5215) (J 0xb8a6ec1557202e0b4ad0d34eabf967f4fcc44966df90ff8b6f7a42f709ba7c3ed0df33ada0421992f30eaa28f7194616e73a2ca7f55cd90c9433347f8dba02c328d06163ca260089136e32a18beb5368e0b26dd919a63fc4e72e64bd696dc0572045d646f0e86a092f40d31d6ce074dd5c177b905091b7c510cd62707fce2fc830bd0b3c0168477ebd8a0f8bb37792ce367d9bc8f6ea80f5a2ddb0508c26eefd0dfe5bbd4b0339469301ff2e6)) (I 0x9b70afe3f11872d7681cc8f4b1e3bf572fb4530589f98182255d0dfb31526d9f7e5202e718cc6075e60b89d80556483fad70ea67468e4f13f8aee1f04f9e4097d8fbef52401818b82728c5b69818f43fc4e9f10cbd0e5887602b6cbc805b)) (G 0x41d15bac45ade077807a517680bde8014c82030109939a022a24045739520230f60f521e19a30989d98a10e603b49442a0aa38df2337b95b7d61681ef41767ccf23ee8c04c9b8488c15bfa653569f2e3c887b3c42b65693075fc8f6aa01d1b834a3c3588d749c424bdcc80bd227fa63f5b408d47bb2776743cc08369ac6e22e9042f2b5597dd7281f4b7f473))))) (C 2310))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T67 : B 15 33161391 :=
  (q (u (u (q C (u (u (u (I 0x15a79017618192d8690e44a5475941fe886c7c6046cd02a9db7ae428f24cab219e6f5b70aff7405d671d22efc2cad5f73e66ae6a6c28227c09a65454fc8cc3795f037c4152d95c38b99a8331b15091d4b48e70f2b08ff573efb264cdda8063ce071e3704c2a7296765d6214d4befaa0cf92be2911bab3662a2395b043ada87864b8118eaf73268e6) (H 0x2a26929436e20fa7fb11cc3eabe9e2879bf2a95dc9c18273ef6c4050205568e90465cd2334926976810206ca2eeeaf33c75a71abbc4daae0ac042aabe87646ca3c37bab0b7a0a0ee6ff8befc24abb4598abc77f92f4b51940dde66e35db388662feac4688f0162baa628857e08f3de7baf621da4c083026e3b0331e633d6185a1a244531)) (G 0x71d397607d15f5e4bb1db666fa780437c59c79f7dddbb6f6735c1510e38f2b4e703735b7cbdb9e6d546af07745d8e41d6cb970598a3cc4002d5fdd6aa203ced12aab0262b1f2da707aa175614d6fb3afbd47d8ba78fe7f7)) (G 0x13da8e5d363b6a7b8a20b753cd0a6fa1e7a9139e22c3815d79c951df89d75be8eb17ce3739f831ebf731ce9600f069729ddc39f030e6d0da747ea8f28b3849ccc3c501ea32c3b140f5afe498e23322e0c33bb7b0e3de8cc1c888ffdba2dc96104cdc26b993e6882424a147ad0a083b5e4351d22af97135742ca2c00d9c90b2bd17d965adc2b166043d0ea0ddd3e5febc0e704bba1a89e4cc130b8ff91b45be4d20f4784a40090b264c9b7745b6bb697888f4a744bdf8a26)) C C) (q (G 0x4a6bb274e911901089469798facab5d0ff3961e) C C (u (G 0xa278c6cc2bcd5bd4f07875c039039dff14ea8a608c02e6324c447c24d5153a0ec1118d5b0442defd69776894379778dbf2eee38fad0ac08d609c2b3af2e7da51e7bcf4eefeaf3ec94c6fb0d9ba5be2bda7f2d790397b6876a18f69d313d0c6b331a596bc7981a5b052297e38f130c404409e1dd0b8fa94072f7e4c2478241c667e841b792fe6f3a03ccd9104982df3a4d864ef85727329bdfb97e6308e6b106ed36bea21741938e29894edcb588b1a56d49edb06dc072e3bd8e8ae528e723ae) (u (G 0x4f96aa5f6b46c193164) (u (H 0x888bb553470adae76d368cd8e3020938bbf0d368d712b7d28ddd70f4e97a446f7807662104acecfe478630f72e5231f92a54446814c905181c29ef574f1949607765378b6f5feaed83a79367e6dac1a06812bbaadb3d32199798262b8123405b719ed4cab6593d73431c7229a3fde3de93c029dc12f9a64bfa4171b9c2edccd312f4104addcedeb3f0678caf5158a9d302cde7659046038fab4996fca3225b2b7d0feefc15262) (H 0x17bd99eb0cfcc42cdb171e8cc9e21cd94761fae933d8cbc78617573f887c5cb78eeb9237dcb311bff98df2be305ef05a33c0e73de387e441b1311e3233824c479929d6213a7e9d9bc717e174378a58370d3ed7029daf1b3c5ef2ccb608cde27e242cb0bbe13877e6f13118fddf6718cd523cdd10ee8286c394d8a36bcf21a5f704a826ec55fb89b6659fa629b2a6580f64e2ab0174fcee9b9)))))) C) C (u C (u (G 0x1307c3cd9ff9dcea8b8b942388fd37a836ac6f93826bbf4f9777ae8e808e53412d991bd0c9f5f5ce95da5ab9937fbccd5d84a7cc4b0365accc32fc6d48b3e57ccdf78a5ccbd5416316dbdaf79c2c69fabb5d35c4e0735d6ce6a8863ac18b42f50c) (q (E 0x1e80e52f) C C (u (H 0x2a5c5d1b953305069ddc7bf40b9aa83be0d130828ae21c0f570a177c0021338300bb9b0b21da6fc7923e36e740a6af0e5e18edc7f6aac6a6ae1089841bae281da9800444838b0d0d5c49e065abcfc4ccf3914b5fa624544ba741c8e81ea7a49be051d71f2595385feb17161d3b39544b51f91d0444110ede12539beb8b703800f0398c88ca3f1cdf0bf8ffd4b3627fc574f172f3dc3e2cb2461400720ddf7dedd904d5a3fcd35c2b60692bc1a4c70794383ba4220b482df45af2758a47308b1c784cb6012c301b912fec76795d7c3f40ef4435649d820) (H 0x5505d7de7aaf13dcdb0c3424d6867ffa55c36d3a99c1b830742a2e34f54fe5fdb9debd9d3a5c06931206eef84005df76cf937b948a1dc77960a847737153c3f4ca5b5eb75e815ba38878e612c046c886f28cdf5531f0c9723eedf7027c88b03875574529cd4f08f4cdb0a09fdd33f5570fe26279bee165f1cb4c6763bc2e2a0c89a29edd56c25b84985f6e707956))))) (C 5632))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T68 : B 9 8096 :=
  (q (u (q (u (q (C 0x691f3c8) (q (D 0x16c09e) T66 (C 2293) (C 2293)) (C 8122) (q (E 0x650375) (E 0x1bf544d1b7f024f06de306) (C 46201) (q (F 0x67d511429e20492aa9538a89176a7a58472118bf2254c0ef03bc242be5fcc1c66500a379ca4943e97c7dfe876a09eddedfaed021c89efeb268a297d91a17449f552f0) C (u C (u (H 0x181a8a57d7c8eb33fd56aa15bd7ea19f1f0f2106c3f236b5d1762ae12593fec6a5b1fd43ded277ce9d77701a25366c1c433c8b547e8cb08e1f3d171aa57d4528804bbd78f18e206688a7f8644240c7759b1ae1641309f319a6459f629ac8d8e1c839ca10e979bd2afcabbd38026a9e23c4e53faa1763fdf01f414592d776ec64ac8846fb0b9730ef582747a5785696c676ddd68f9dba08bdd65bbb96275dbd511063ea8cbf731d37f3c718153e069790940665f1bc0277613) (H 0x52b46ef4e1af78375a7d5c985326d415218de33fb498be6a8808bf658bb49a5560f4c3c1517b5aae2f343cdacc2e705458a85d3598f4b40ad7bf328b3bcaf0c3a352ebafc08d162b7d1ef4263c2adc7699446411c672162d959ee58083ff72fdfaa16de2179f9b01eb806f0a00109629f4b2d8f5118bd4011ec17e1e93afbaaaa0fc5aa6a4a5fe5550135b03c4147ffa951dade25b))) (C 2310)))) C) A (u C (q (C 0x1f69620) (G 0xc4ebfe1e03c391360bc843053ed2471f53be332a3b0498812aac6a3b8522bcd88f5b0d7489acad1696b7f633c3e4f88c9a39556a4f96bf5d19c8370e8a052c4fe8ab1eb1b4efc6ff92ff0fdbc47666a3c29e6f7ea7f0be12c8d5843161a7b9607b7b97518bca5002e5d4517ea3ce41dbe8af5007fbc1d6d308c8e6a9990231c11eade17d55b45fcb42040c42fc842a1983adccad093ddeec0ec4398acb7ef3034a17005c0e4bf260487383c29284746a556695357f808ddb2a2afcb6aa22d758e7604f6ba2b3bf496ecffc1e4e99810bc2a8c7b7e7d6c5fd6caf808b) (C 0x2eb4a7f1) (q (C 9494) (E 0x8c15c9d8964db098e12bdbe01581) (C 46201) T67))) (G 0x7074bc1357588c792138503db9fbecdbc8dec889ca48b0c492)) A) A (u A (q (C 0x430cb8b9e) A (u C (q (C 0x95536) (q (C 46201) (q (G 0x1a762b9013f9cbde5a4665f916d2303c229b1a708f96afa2f202707152e4cfc42bdf315547d118bb3eef20b5b6ead287ea3c017e66c8fba9f26442dd96d416ee6d0080b0a8a1a231a3fc22e0d37d8e5664f591488968e9a12941f6908f8f184bc52935d0434760a00b1ab3231f1de4cc695b3ed416294dbca4adff98f6ef7c7f9aaa4c1672e2362796d0b85bf31fc491304544f0d0dc06ffed7b5fdaa59943b50cac5f293b03c7758834308191) C (G 0x11b92a90e8523aed0c7b665f1dc62b125c0a735f7d7faaf8bcc7c66fc3a6744f9dc1e419b7a08ff4f2b82cc89b9a03de4f7ae496d2a817d4070f92831913d7a82da89a0e9c9c6c4d248763fc7e6138d7a15ed9bd34e0492208bb7bc028c5e6626a77a999d847c4ec6b43d7cba22f5d5c1503318) (C 2310)) (C 2293) (C 2293)) (C 8122) (C 8122))) (C 4989))) (F 0x265ad6df4d8d0c632b3257b205430a1a1f))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T69 : B 4 7 :=
  (q (F 0x182b455709405f0785bad2f1cca55f43ea8a771e240dd9b3f948e7af62fa33fb) A (q (D 0x11e68bad5a83c6405105f69) (A 8162) (q (H 0x1faca6c4e3d8c59609150825915219e0b60dd1a626816c4512aa162cc1e761e07205df87da66c96b70553cd88aa4daf183cfde0) A (u (u (q (u (q (G 0x14a1f495d941d4347371b58cd459f33a8db2f6fa96a3850cd7a99be0e24a88253af839a7ffb0adda15980af5ebe4c3c55a853f6a2400ed08928b38565569c2f6d1557bfd10057e8ff0a6af39d0fc8afa2c17c40b2b44f985890d29c50e0478d7925a7ff91f4ea2a8e1ad1f190dd31a8f) A (H 0x1e657b51a4c1a532edfac6f3e9d6a6493c2570693c8cb69c9c664cf55243afbfed3e6413c53bfbdf43d181c01dc3cdf35324dedf281f76452cafb42de4c096691a7101e86bb0bf110ad4df1667ec73adbf83ae53b87a934329a06d6b141ca684b0e13dbcdbd60a70b8f5bb51c2ef47102f1336bf7569ac6e2b357462da110d490c0d693a465e657047e846fcce60b5ab9856f5d894adbf09558bc8c7228584d5478c9c8f80ea1de732a6b779675d6977c196410d98efe179885f5ca15ed113b92e48b9db3b24acadde7f9b605810bf53bbcc9a8d69cd771647c1dbf7ee2f2da9e54bb405e99aa7b1bf2d66d372c0efe9194db84c5f8a7d187233a738e978b83) (H 0x60648b36ff80a096f706180f586ef16bae662f3dd4c0c7e1cc1f9554)) A) A (E 0x1bb05fbbf774ebd8ca4c06d6eb3a462c35fed51c073fc3a4e161a2b5d386237845b7527) (K 0x13eefead9356f790ed8e899faae81733b383344f691ef3524dd8a33d911aaa28e15a595d90680d196e63a9e6ab1169044707294474148003c00c)) A) (K 0x676e949854de5042548c377c2d11ccf7ed96b02be5f41b13b5dfa031374418b0f2aa1e656f309b386dff868175fa86abfd00343720a3ec1e6acb974a7c039dba7a4b48e8c45db79e9943e3860eb2b4eac9a251d29125846ff1d10bb346cff17ec8170fcc35a339b02cb71819cf3858f9454e251224e96ad77af425c8f6ee518cd5703602b68baf68104a13ca1269cb98eab31e338a44a0a818d95d27705a18003da65d598e83ccc8f9bd3a40e69312422e13ae1d0ce3e92ee7eb983ae533623ccee82cc9052999c5c8188f6e984282d1683e150ef557aece12034ac66becef3b175183d0507ebf6e0dfba32536856546bc9d5b7b1e1a387c57b0f4a4e7296cfa7c1315989b38779edfaecfbebbca0c4bd7ba4c4d22b91a38c71142153ec3c46f995762a6024b2645)) (H 0x1b9b1583248a9a42410f11b51d164d4dc32942fd37d774b6b71af6bc6e76aba31be86cce369818f3f413e60065c)) (C 0x9c34f44ebadc5d74e0e34345983)) (q (D 0x27b6123dd6a9bbfcb71bc64eeabc180c4ad0c6fd38a38b1fa0) (C 0xb8808a29a5cb206cf010b24d98d0a80) (q A A (u (u T68 A) (u (D 0x58116c516) (q (C 0x38c228e1e71e8534c5c12b8a7) A (u A (q (u (q (C 0x95536) (q (C 46201) (q (G 0x30b85dd3c7b0cf5f694d1f168da4691ebf1b974d64570540882ef60b4b16dfd3744a1b82fa9fcac72853e8a5393dcffd91eb47d398a7e7d963040b4c1f11a45834b70aeb44c2a57fdb5c71c19e6a800d6147e143888ea44a250acce96a2220c70d9143575ca923df18eb2cc60885471456f8e06104809b38a1656de64073d81848d9ef01e024bfc543cfbd947e4c5de3310cc8eeff3ceefbfeb1f038773bb28c9f66946be4944007fff6718164fe215748a6f088cc33e117099953ec88e99b1d84a131bdd3774ade68e8dbddead98d6eb613cb20fa47046fd9bd23057f2131113a9d5eaebbae42a782647d589a99933a1b799ab2ff2793fc93b94fc0dd5df20fd0e5a5289eb492db56e9f474ac665ee669fc4ed57ac851c) C (G 0x9338951ab12223d2f4ea81e0c1100b95884883a7c8cc689644eac601d1b100c14b8081ccb5989b4b213b5859fde662cf082e277aac3b3a015014692e525ee8b09bf9efb339a6e2bfd87cb293a2411a5426147bcfb912dae28ec3a0ed6b3d31f6fa251d8ee6a34d61871728ee8caaa80cf703e55a0973dcaa97f4a0c4217f6e5bc4b0910f12a4e47ca429aee5eb19fbe427c41f70cdb1b7373735fb16ffea3eb578fe675f75c8a798222f2dd4242ef90545) (C 5632)) (C 2293) (C 2293)) (C 0x5568ed) (G 0x1a7108405fd2624416eab606cd8bfddf133e4dc4ac693b72e3bb7a505421634dd9ebda2d63b9a888b574f61b7063215b7dda4b747e175fff2cb4b2bc5708fef71afceef8b18a86bed06242705844c0fe5018dc5750a24d5b85488c57dd16ee980bd2a060eaa52af983db9d178d10e86a0b6d4beb859bc63d8fe6a96e4be427462e6b50c3c11fd426ed2f917a57af6aeb00e0b05b24a0e1e41303d338a0ce4b3bdf4a054828dc95a661d931c75e22f7c2e91d538640b196522c639cc6c26e97ad3671fd2de1b3252b948d0f9ebf57cf785f3f08f8bebf94f42bb6ca784bab37835e5bc05c9a6b33e8ee33aac61face85a19acef078ad73c3e0417)) C) A (G 0x1d39225db445cf2065d96db2c74a5fc482088d661708c634cef0b18ecc1c878b70e9a3662359fa255a0a5087179aeda7750384f974d46cb5d8e0888c8b959a4b2c7890c9ff42064a1aaa726022279599f2871817ba33ad61d5f7b12e5a8a7d436c7514463c7868aa192d71642b836e9a8694dd91eef029cfbfcf4bfc8e4235) (F 0xeb6c152547bdbabb898484bef268eedc4ad))) (C 0xa540c)))) A) (G 0x76c5ef51f16d37d92ad56b48fdd338adc78c25b7010f72992226724242d834b81e0790606c94edc257f0685c489da909b87a5b31eb4b2ab0b7f2857f0f8329ed83bd3334aaa9ddd376a07f696255811dec56a384010f04b800e3abfc6474b84d2f031e95ff7872d10fa92984200f52b7a2b80df482ae5167f448f1d451bbf6c3777e5c205d024ee5)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T70 : B 5 62 :=
  (q (q (u (u (q (u (q (G 0x2de12a8c60cced4c4ae56855d150a6c4dbf72a110eb1b9001289525e30351beba6f2c967300ba8068e1155dbf1dd00678e90de19ea190776952bdeca0832ef2c4e6b1c7e4a44affc504bd6337b77659) A (H 0x2f093e356bb9065024ab3f7977aa0ba28b28f414161708fdec5026b3d24d0aa8eb253c4fb5d02d919955c5ea472d1c0dcdc9e972c0915d13abe78bd2785e06a7981904683d53ef83029e0d35353aae3cfd255749ca611dafb5af0ac52703ad552141166fdb3591dc09c844c7807bfbac595c0022890a352052b60e6dbf9205fdde2c5e42d9a7ab043b571d3a49a707d5085fd85a5d38d623fb720a04a5bc5eea7b53939ed518d5b284eeb0deb03abf0a9d187fe029165bb0f6ecb83989d2d35b50198923660e629423f97c99ede03eed57131292785) (F 0x26505d9257cefdd164da68e326395e5028a2c984f384662fb97)) A) A A A) (q (G 0x24984ce2ba1f6383401aca0a0a9522775a0ff1b1b8d7aac2e1c2c624dd8abb3d3480e21da) A (u A (q (u (q (H 0x4e026d8b01bfbfd50f89d4d5c9e2cc780edd18b41cbba7570912a51c5332c745903d5790fa82e84f70cf8f897a4248afd65c99514edea97d8f2c068a813c55ed3aee2d92dcbeb7c60cf506c7b1766a4e41d3550125d88c7c06137650ae1c7c45d75dc46c7e61bbe2c8985c797a4f5f81a0a6c671c57067ead2b585abe56781e4eb72a4ffab6a545532ced7373571764d4c06d98534837090fe91fd2e24414475a52291fdac17c4d55a2ad08eb10925b92ba493162d34d52332e84eac1fe18eacdd5eafe0f44d235db72f1a7c585c5812304ee615202b95a9c87306) (F 0x25d80f52a8e1762aa619d4fc5fa769fe0d6f2489b50cdeacecc5b251a5fc8409101b3560) (D 0x1437f693ead53d5fb) (I 0x1371c189966fdf090145e3fd2eef67bbdcdb1b2e53ed83d92416ac5f17416fd05bfcbd9220753279f64bc2809b65f4aec7f4594baf5142018937bb07c84ab5a2ab1f7bedc8d42687a502adb4ee07708f392d9b7d95bba8c813c24a6e47eb1cce58915018adb6fc9d8c91b4b6430c)) C) A (F 0x11f6f62d2c85ebee415889c9c6a0b578bdbc7aa36f406a9fd394aae0222e304) (K 0x4ed085509a176567ff3d3ca3567e1e06c337f0af61f83f88cc9cdf31b7d338252ada6bcf1b723a3d0ff0f1a3f7d70483066c35a7911ecf8f8b8b0f8ebe52a7058ca56e912d12db4e0e161b17916de73c87b862f4116ed241fb372f21e0dc8479718b))) (E 0x35813052e8c18699acda8da4c07a))) A) (H 0x2a133d1eb7975736b56a01dacb7062e8e755fe139ee6df24aff834da85161e8021ff01b524d4e3c56b74f880084519d76fa1f86b965a37cb3dc9a191f34634ce412cdbc651a24eb6f0b2f927a5add7d29387dc0437930394e68b10cd50f67b816d2278aa) A (E 0x137c31170fe8c9fda2ff6b2e2163a69ddea3b)) (C 0xb765546) (q (L 0x20ff24e4e8206ff06309b977cb8ff10822272bc38db7beacc409415c6bda1095ce69db658e7dc3c58d531fef49e8f47c96ecc0f33634f4af4ff55d7dee4b9fcc1d00c165f8171aeebb411a31e7639c5dabb4ed58798c355f15d5d8ce2a695c6ab0659e279688454d4fda2cfe70e666547ff) A (u (F 0x1bf8dd5ca78cbbe1bb9b44803fdfb10379b008a985f7881e2) (u (q (u (q (H 0xc0975dff0770ff2034c17af339de7c6e7d03f7143b0f0314c89e00040400a4d9bed589def1311e2d2f6a83711028731ec7b2e5367e27f2218e861c26664e26d235439e2da63af6026ab1eaa28409bc498ced4cc36c82b25835cc8b1dfbbe6ea6855c3a1f3dfe4a339645ca2a0fb88812ae47dd77ff3e26649a8ad6506e04d57b296e20a855d0c3c21a6ab09a73b830c9666c5) A (F 0xd49a4ef9e345db3c1c470934d4e209e44238bf2de9cd25bdfb613) (K 0x3010efaf33b84d02f8e007e12f6de81cd846017aead97b787069e31e9c8ae5158e767f2065404cfc7947e892406800142beab8979f62e12ff338ce632d919bd9fa1c24f7514529a5c5550309e21fde9d5ffcde401717c0e2fbc94de00dd394c87f07e0f0375bc4e2493c5e4a0bbf740faa347fc451154568b03f737772d800199d2f90cf06dc726a13c5ca17e4f3f6cdd7d5ccb49229517100f)) A) A A A) (E 0x661aa1a1fda11b00ccb665f7e7f8edbcf9418612fa73035503c04bef523e33e65538d04f5d93cfbd1470a62646))) (M 0x113a0a76b17615ed4bbf0f6a6d491923dc784e8a519f6c88c8f258611d100fa9862c20b56ccb8b47229d9f66f1cb917e868b3f22455b5de506ce0c245e01c8f8dc55069299067c0d05f91605344f2bf753)) (D 0x2176d16d8dd01bf5cdebe35952d95))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T71 : B 14 16515115 :=
  (q (C 2293) (q (u (u (q C (u (u (u (J 0x1a4b9bec797c7bc4b8bcffa51048497db55d74d655c07e56186a2e69d055bf0e2cee21b22c878c97420f0aad05f8e9851e773e01ad656750793025c2c17d53a0f82d977715dfdc8b44bb2ed05bc7b68e1cd06a90e73390683278b8dcbe7718c85ca607c1f41b2af9fd13f771db5d72b676a5267cf9f3cb028373375b21c2887c07e6b2d084b4e5d6f314f2f2eee2adb4e4fd3f09a8d47ffff24c1fe89aee8cdf9602f9f1ea2979d2d9e4bdce26330349a65c39fc9fa7634db5e21c8f1098d64a283cd2234f0b13007008c87b2077bd4c5b853c3ca93b27b3d1089a6782a62a5547b25b) (J 0x2839a4caa13fae062f6219a0256b3f842eaa173f79d54dd5a477ec5a3c990e04258d5e1ab0ba84fc5a5d4657657d04cd9f38dd4cc3559bf79654e698be13e0428acf55140e9b39ec8863c4fe0316857901512730589dfc7860048ae1a5fc0f5a80ae8419d517a6)) (K 0x28af1cadce6a732efdae47052cde83b881d947b2042006c6bd2b7f141d6adfa90fb9e322b0dcd57bc55c543ded5b305ae37a4d66c843a4dfb12fe00815036c7b4e27f85bdc0adab1af707ed892036ae899151b282b719d59222ce43052829e4b24842316d30c21bd37aa73d260ea02ff6e78532133595e1005719a30977f9e5aa19fe1b6612ca968a838846a6328f0c546771c6cbe16e05e0e7892799e0ae81fefd78be948b60061bcb217f5e2f2ca2eb80c80c10acb270b0556e995ce21b49d66eb86d2618668be9a9345bd0fd9f3ef6f5cade3b5d8b6b01fc4ce58c7)) C) C C) (q (E 0xa7f86b04) C C (u (I 0xf1d7f8ab4f58f8ba27e4181a3d26ec9f5500f75ab7f7e02d92ff63b4a4233133a67) (u (u (I 0x7a99a3e7608474ea3827f6831fc410f61597fdd44ed2e94aea0994e1ff702273f83dd4a388260103788a4e75fdf74b759ad3ef5bbe19672dee1603288938629ede31ebf23129fa31f9890ad726392ba70e76e84b436865d6e98672dc3d3a4c238e0f16282b9500003949877284d7cfcf66d957ed05a72a8cddead0bdd9f6aed7342f715396bf155a0d9945369c93ce6427bdae820c34c693a6c663d52feeab360a909b5ba28e14cb86657ee709da0fb1b75159fa788c3f0121953e785a4a21d6964) (K 0xf5200a69a60d81a05107226bcff46888cbe0b2dec74d3b43f5133df05db4245c9a72d457d999e4db136421a07f29e4a5fdfcec3c272df1f1a60d65898b0a0f9c8a3d851970e3d6fdbdc3341a88bc8190467a602d1282f18f75807ea03185df1d269fdc1d5)) (H 0x61f09050e91ac0d31dd3e2bb01f32a4d68fd51ee17e898a80b98dc981c87773e7770e3289271d10dc9d5e4200478f103dc22810c59b97a55758ecc18f3ce7b50cad0c397b6472ebdbc20b1fc91b43dee6dfbedf9dfd2d787fd5d0f517ed4dadbadc76ca3690d))))) C) C (C 2310) (C 2310)) (C 46201) (q (E 0x47a37cd98d22d) C (u C (u (q C (u (u (I 0x5db7abf892289ce50955eda356fd4f8614fe1e4fef671c2dad0d9a76027cd3edb515302fa82d66438849fa2cf39ed0dce70f902fb2c59dc59bbf4e88ac84fc72c90b6b5ca8c896dca1553f2a379da48997222d94f28e2cf8befc7e791a6969e46f69e813f1f34de7fec9e7ae0e275ff79bce6e9355ebabc5a28910614d79ae001c1d19f595f9e6ee49cc6371f9a543d59a9ae798cc030eff32f2efa74541a56cc78c07d0415cb) (J 0x2e3f17dbecd438192aa12cf0b6239958aa2eea45b6c475d00a81645f2e945b72987df50fcb2fe1f1bd34d182db33f9d8681a494a90588f2cb6cc35074b2287a5faa80fec456927de2f435b1d9138b3d7425bd6b6f71acdd07b8d051fc15fc4b14bee70778ea0f0d1306e8432ec8e85dd7a94d9ca4d1c8a57de41ec0df0ffe2303fc0a3cc97a695360bd33c2aee3f5ae2aea5efb416bb2ec0f94b9d1ae425ca9d84709be0a4ce8ea97ac2105155b2ce4cd513c1c351a8c664cb8cbab010886b41d)) C) C C) (I 0x6e583b8b0b76c08e7d9a3900d3cea309384a1f40c15c8684ea3359affb11860fb675982995246e6228596441fb77f96cc4e3cb79df9951f5c233fa428cd261f3a2abb3ee4fe514975919973612aa4e4dbd7622bd36caf07536f934e500c844ee0e5ddda88a07e3b13771d7839fe262f835eeb6525e21acc5cf5c75cfa1812fa560ac5900c9b8daa68635bbe7f34312d0413570de545f6336bd7ae6fd587b01a9afa54b08d4e2e8c4da9524efd519c2bf245f00627e1f8c17e3ee3f184fa3a10f))) (C 2310)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T72 : B 14 16517761 :=
  (q (C 2293) (q (u (u (I 0x1ebf6c189d1fd718f8e3200ce0233da00e939871d751c77d90020c585981f08db5e4fbda02665feca22bbe35243b02b2d9b247a2f0e472026f78a2e3b55063753ef11c080444fb909eabccaa7223842a8f6f63b0c405fa4d53b1694bf586da209114859e6e68ce21f0746d81f118b56600a41f9a9cc0f3f48c0a9284ed668921e1a48d2905e9bea41514bfd493342908be80c6c3762cfdcab73545a287f2a3fd7000ae1130368a12f37d394cdbb0ba220262237bb02686192ebc185cd905a893d10e9fb6c27b6fa4d0f127b6c30ce5f33b8809fb2eee480c1cda132d16da8cb96b22484a31135813b0220152ff6b764e32008ce7a345b63) (q (D 0x24fab3) C C (u (F 0x1f7771d2b8762d8c3671305828a) (u (I 0x1fa69746017bbc8dbd94032eeca2138855e6126e00aa5234f2911e810aee3f6783a8ff0135d48ac1864cce9216d91306df07f205c067d6c44598a14d4635cb408272d6ed047768413b8992b9a4b29706c7842c00aab740887f2d8786b9d917cc5db06695bfe39465d95739f0ffa4f17bb25f35239752548606ff6b027dae66f2a7096646ab3ddbe3198c525c8e29a06da7abd85cc5a0673e8944d23f9e2ba08d57fcaf72c8d56f708dd794686bbff9ed8e5cae0a82befc194c09f17cb14f6b89edc085c2602a8) (J 0x60de5767e6fcaeafc6c1bb9fd29f61c87ef9d1e031427d5c35c25aafaae07b93168e4a91ee3abaa3d269a2b1165ba4a114861707db0374abc6d0b60049171ea620429d8ad0ff7ca5f57ff1999e3de91e0862456396b1585c1643727462773522c9ef829b78e961c8f15e6b9a1ba44c350c4f8101bfa85d7afa251ec12c168cfda00096d2be))))) C) C (C 2310) (C 2310)) (E 0xc409470bc) (q (E 0x1574f3dcf7ca1a0a4aace5c1b9a4a6121f22663e2) C (u C (u (q C (u (u (J 0x5fbe1020929052ecef75a00aa323251d0ddaeedae6d16ad17226fb8d9fab970be2931d20f5cff4a8814fe696af87ab99816c5feec26600fe7db0234bfc07d588f125d06cf3ea4e7828e528c6a8f170a8e75386f2d13432d4ad551ea09dedb88390cc4db0a0b7e2423c7a41726243099576e07cc26fc5e654d66106a727c5c9eefd3e7500b745491883ba5f6a2578f51ac44b0c20cfb05bf7731fa7e816ba22a0c056911afc85f967d4d2b67746bda0caa5b07cde5b97c63ea0aabbee99b2) (H 0x5f6d7bca9ed9c27c9b5951e190c2874a61e7c1c6116b7c24fcb1d5e02f5dfe7929ab9c01e596fbd17be82a656a3ae0dbdb2053147da5f1ae047e1489bddb41fcec98ba080a04c5a8e6665bc602658765558a5fd06f83f49dbfc02a6b9136dd85a9d67ec2d867b8ca6ce626d9fde5bd473)) C) C C) (I 0x6a1b9e7e0f60b3289b3bfb079c90fb5dd2d4b179ed26c30b0b145f549883d1136f8e2b79b7a6285c6ab553d0e36f6b03fbb37a088628c3cda7084cb5f61afbf3af072ba6b3e5796800151d554e0e72b3bd44776a17070f0febfe2aa08b71efd0b11169fc732ee42504be0613dc4111c02b56bf5c62e756736792f0069a2ccd51d86f892e2e22786297bde4b4acd25c1a3520d6c8064c17943359d6b302d502f058916e9bb494724a9a0a4f7d40eb6f9c207179ba63f519fa70e9aa198fdc6a107144567bb68a01b5411e4ae1630cbfcbe6829a8508548ff854973de196c90485306ceb59a832bd5e272a80764c))) (C 2310)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T73 : B 6 252 :=
  (q (u (u (q (u (q (u (q (C 0x139d291) (q (C 2293) (G 0x2e6c28f8d6c6898d3d5789a2dcbc2daf74ce221f9d1dc0ffa224a8deaf56d13b2b15377341ddb39ba42023568b2eb75a3d032b65c1a596c544a503903688545a4daaf70622d0252c504b385a9cd85f915d0a9c848fb941cbe56bee0abf4321003512b11b339209d308f8920463a3514bdae4a35d51ee9a8ed9f9fbd1e0630ca593b5e071105c64c3dfab3cccd940110380661548786d2e3a3319c334491161ce3d899e884943b876b8dd5b5521cb57f034c6c7c0bd07d79840a9042ad4f02d7a9) (C 2293) (I 0xe2355b316ae65d87bcb911b569ea3ba529b82ab31e3f92845637361368b6f93b0f2647afca68be555b9fec247bc1088d24504e4a86e667bb9117b824bb11cdf40ee3c11ab2f2a281591247acee61577ad502e29586c7dd410113bf34a4912f5d17f9831851ca1a8a45e3844e96c9beb148b5076e706228abe8a5aebb8c5ff205eca15f9fbb5f3b63e9619481c1d3815c818b4ac18683f8324bc3470c396f7baa4524bf17aa5d3c94ac51fda291d7750bcf59aa6e7a566dbb8605bef52eda4a6b0308f6de956427d7934463591a8591abb8b8fbbfadfb6e61e67dd28cf2c98a6ca7b200f3fe00b88009c0e2c2a5f022d315c2886f686e05fcc911870e9725bd6a62bf4842c3c5c5012bab4e5ae4ebd8150f29838b3718e90c57d7dc0637b)) C C) C) A (u C (q (C 0xb96f6f4f2) (E 0x338ea2142ec70cf1df8c47b30f0cb91a1) (C 0x212500c) T71)) (C 0x2533f664)) A) A A A) (q (E 0xd5f0f4e84fb906f12bce9b4ba49910df6) A (u A (q (u (q (C 0xfae5579) T72 C C) C) A (u C (q (D 0xb93326e1c1) (D 0x18220377efc5a6) (C 0x36d1c8de) (q (C 2293) (H 0x12e9ee418f04165e8d6ca0fa098f51654ccc0aee83423731f383fd886859542a631950733ff46761c6fbd9cfd4c1037665c8b5b33e300b3f09a2904f0025b745dfa9fbb7c36b4f800621dabc6e23c4ac6c9242a3efbccfe03023f4c263494094406d941cd72dbbd121e49dd69331f80ab509a8a491d05181ca843fc3fc0952d0010a3b5211a275d9f43a9ba05cdcf7875a6a90557e4584c6a38c7fb75f6ac00fb35bb86f1330a43f082370b0759ca11289bd1f48c36e26b23656ded68cef692bd629e0e5a785e6a423761fe0a66b2b3d690486854790d028d46d601b5ddf1358c0376753157ac1b0b0230f09b8de2e6f1) (D 0x441a6) (q (E 0x176c712d93e4a1dec568d7ae60331) C (u C (u (H 0x1f5efa30ab1050511a982fc79bd5bd928b1144e7bcc6f1a562e2ea78395bd60013896866ade590ba1b67fd0cb1b42558a45cacc3bb1f8a526afe4ca3d821fb24ee6f74ba6a01c1084b8d1f88dd4ed20e92c0f21f96a47b929d5659e4b4467fc987301ddb7911fa) (J 0x2f7c20a919d0a0b818312d165bbc63de23cdd3fd7cfa88c9168f0a786ae844fff96dbdf4fdeb82d869174587c109188dc0382ad5df1c9a7dd44ec415e7cd4a47df01e59fc2a57916e2e654a8f6ff0fe0fdd7ff6829050cdf884511e3e520ab8d883b7bd3b966e3a8449d4325a45d4cdb3867a46ef9bf9d8b5979a0f7e0a50de699e1630c8a2251789e56834870ade7008e612050ec0fb47d7892ba05913d4b3dfc7f1e0831034c27b1dfa2125c1aa720c93f9f4fafb))) (C 5632))))) (E 0xca38d9c6024216e2))) (H 0x1490f5a1a4047ded9bfafee008430b7a877b3))) A) A (C 0x8732dc45c7d3c12) A)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T74 : B 5 63 :=
  (q T73 (q (u (G 0x7f1c6262df044ceb2962a78151232d0c321295e0e8d20fe16a828918ae21fa0413d259e54d528f1060e2aabf34a85ff033ecdeb0c976e531b607abdc4de4370976522140a9d2c7bfb19382) (u (A 2654) (q A A (u (q (S 0xa575b980a535a51451aee8e2ecce3305637192be6dda38c13ddd1121bc70749943704b48c46b32bff293e347f8ebff3d2b11b226f16fc1d3fda5d3987) (O 0x15bebde51a0132b1d125d5c3e5cdf2ba0766e1c2e28fa27c0e173b974507cf7a3c1d68b1bd671e925e75e7484f0a2ecfb155354850e660572b61ade5bf9b90069bf6b21cfdfc5e3f2d25ea194d1b9a2130ad11856d3f8a7e1e37d21691b2f3f8724f23bf0f9d3b4add1399d44cdb32b3a7c86c400298cabb09b0500adc0fb19bf4c02c9bb23b6de71199037e2a0f14206c5c0826e) A (A 3161)) A) A))) (C 0x1e536077107bd3e8a) A (C 0x106be71)) (q A A (u (A 2654) (u (q (u (q (u (q (C 0x12da727) (q (C 2293) (H 0x3ac16af344af639ea136ebaf86271a947a48856a5159ee3bd5a17866c586a14a67a8e68381da74472fc4a285cc033d6e549fa6381ea869d2664a8c1ce63eb3af82ad30d5e206f7cd5a20b736efcbb8f4c99091c01db896c04382db57390db886f898a6ae3e3e2d232d350c3bdc03109292281f1c0890ecac6da6a76ac98e51fd77b5b6cc9760166e2b22e1fce10c62ff1f1c166ff5e6f7d32eae395e8ad05f5fb084a2daf4c2cf3c175a45bc37510d967a342ee69c520cf) (C 2293) (H 0xaabd51842139beaf7e61843bdab65ad3cd10a0e91184520b145aaec08379bd74158f4ebb6fec85363db798cadb40800d8f8a9d60a134fee58f2034b72682ad56a40c49c2de25b99d118bd3925533af247b4a07075b21b600b60bdc6f68dd1c97e61db254208fcb8142d59f0d630f0d1c591311dc67c36ae8cefb61e29396f9d9fbde75dc81ccd80c5220a8dc6301d030170304e8f251c9b14527cfe7ebb7f862e2ede01cd6e71bcfed61ecdd46dfb8097425a76b280cf3ef02cdb3b85cc59479e36dcb5a61b1580b17ece1f09a47b835189a9b5a6a7efdd501c4dd391eee21d)) C C) C) A (H 0x3ced248a7bae970ca36f82dc01aa498bde119849356dfa4c19ab2178688f60601c8210f9e7ab1c57838c113d548b1e6bcd78707b3324e123f531f36bc0a210af9dd7ae1543c6d379d418d79619835974f773af6b81a1a897a990f209c4408541cee635cee4e2c7c31287d065bb37c6ec07c69a9b35b1a66b34b73f83ff12ae3f8a2b041042d7addd6d25d679ff3b6052ac2e30b39b105049f6da8e908a14bc62f81ab6c618e3417142906bd8ad6339e0a86196f4bdd0a1b032c5a5464e7d44ad6627971f577dfb8797b0818e1f211c6a43760f48d582fb64837d44eec69c5fdf0645094e4f672ac9a649790f73db01e8) (A 3161)) A) A A A) (G 0x230f066c06cf09727ecb03b252bd72391b4ecb3ed24e3cfb75decd13905939a4bef172ae687c6fa3014b398977a0493b20fd213e7e206d288ae369083f02a63e6f4a24a7457546fa021be7111df8e25ce260500eb934feb8527de13815f15d445cf0b9d1dbc50fe0e599e4932a117ffc8059d850eff7ea7743ff1da825454bdf2e676ab8779f562bdea67cf89b1abf658017c9d235bdddd3b168a6eb62f70ff12b2b829cbaa774d0becf4f598c45110e9c0b9c22e3e90132676e4a9f5dded573df33ff5b88999b3cd8366ba46a81eb3552f508fc6af03dd796ae46990d30a07a55c2adedf0da05c7389e4e0a))) A) (G 0x6cdc4a909fc705eaea035b9aa7b3d33b17a77f42793725bbb1486229a11eb56eaf9796ebcf3f8e269f3aadd069b986da81f86a1e2a24404455f05ea0024db8ae783ccca47166968313781a75c88464445e35dc3b659dfe7cdaa3aba080ca1fc6084bca8e422253048d4ecc85251b264cdb08189))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T75 : B 4 33 :=
  (q (K 0x38a147fb9644fdb2819acd635c8df4779ae9c691449f1a8d7fdb1ea2d0492f17c9f8beb776aec7a06cbfe772ad28660392c0970b52cf97ce7d028c711de05ba584648c4840f0024bb4b08f23cb68cd913a63cc2f6d67c7c8239332cbac4423fc4490939e44a9c2a71476992c7edd32ba8cd03b783291e75e4cee0251cd758c958280e8c77ca75a115ff47df4917834d9) A (q (C 0x2228e94b) A (H 0x3bd545fcda9dc03cfb4895046e75df3971c40b51cdf790a070ee6e136471d18193bfd93ed360e3a93fe) (q (u A (u (N 0x183ff04c3fb723fe50cec2ab72a4843f82fa12cfa2dbfa3d4eabfe4a6ed52e6c05c41be13eea98ced57e0ac78697da8aecc805c8a3224f4db2f5e17b684d1dd35839f14a58ccc79a9e4376b3f9053d555f78362c7564a0c3d5dfbc0557a63e72e332db37e3dbc8bda04d5a811fe9204d2176824a94b90a9a75e3c8f190a033aec8c747b9927159b07460c529245138943be8e5ae34e857b5c73a599f6cbbb272ecd4c6b6d66a263cda9c2e) (q A A (u (q (I 0x27cfe37f99dd65042d62d618d13678c53e46d86b302d8ac3b07883cb3ad846b26d75684e6858f7d939da7c33a4d38dec5065b) A (u C (q (q (q (F 0x32e697e109bae3ff) C (O 0x682470a92b4fc23bc4657a00d998998198b69bc4b14395f0590330ffc79ee974d192723493fad4f6e5f09859a6dc6714b072443aa518e6d592d4e568ebf6fbdb82ffe80b1d14c27adffbd75154a3271147d5cb4c4f526083069e6eef8e8205495926e137fadc10f48fb9aae3b1b9a78ba955b9cc99228dd537662b058) (O 0x4e83bdc8b0db6335b39667d38cae6d499e8c77397f24fd9bec54aa7507e4a1347d05482249abe52477d73b192a278b5c8a700dce6ef1ad9c882c64a3d18e4250badb4d6c52ceb01e909acd5a11068380e7a7a7183e5b12228b92dd768796095162fae68610a6930e86a165b56782bfe6e389)) (G 0x3e01249916df76b549fc8b6417) C (L 0x19980b5a773bbfa8f042f3c5bdedebcb1cad5bd94414d8959529834fa812bd4cf6a8746e14943811cc)) (H 0xae6e6ff9ff01c3e3fc7118f9bef6147d4082d6d8968274890615b82f9c01205655f346337) (C 25044) (I 0x13187de7469d89b5ff740d9f2143a6cd0276a0395a3))) (G 0xf345e51b346b76ac8e42db9146d7464a8e57724dc1452bd6)) A) A))) (J 0x17da3d6178711c26ecea91e80bdaadcf60eb32d3a75b3ef82f2cf8cdc063bfd2dbfedf47bcf370127ef1cb6ddab8ede4b83f440e569f847f299789a8a8e0d1fe020f48833) A (E 0x8b6c7a28e1ba8c3016))) (q (G 0x213e2cfcbc12d1905e1739dcfea01) (q (H 0x6c35132a3d43c7fa43574145646c7ba2f85eba72ad20d922f98d73c4c6cbfb3a3a133517c43fbb3def020f6f85beed9a79b51062fd3b91dcd) (u (u (M 0xf848a9c14722d06c6dadd7e7cefbe8ba3b565cd3e30a1002ee974109f8b72a35d4de98c9b1bde6aaef2a541316de9fef0c051419b36daf7da11007cee153d93e2b2db97ac5c7ce7897f882b46f07ce08dcee521ab94884402cf69a02e1daec3822646ece1a5868bcd52d45cf3273ddad5de3c852b1e5c2c1a2545a6a6e3a05d6fc00d3ad9067fe0b596c7d59f) (K 0x256c4ee86b034cc33158203944fb932f3110efb52e4de803195a253b6de7a9941f3c5b78013f09492d598a129331f2ab0bb45ee04c28d0c4482a411f613be5bcfb90e2f3c9a6742d692f55a554a7a3e0332317b9ded64460c19ab24a88d6a98375a8b64a43d3a6c22657108807afa5b71462f9737ee8c69377a920d3bdeee82e4b6067c8118518b1c265796774d3a72edb94c6e76a5e247a68b65c11b4e3677309c0fe7bcb352bf587b3ecafc8cf4bf59496911976a192e51563ce9e773)) A) A (M 0x13495ad44173e100bd2e4c334e061fd29df28028cc5ffcb50dae2d443b8efde7d13f8033c0d9b3d1b1f8cf68b8f7bc54799bcc37a2fded52e1c535c6845c34274dadec53fc565839fab9e02b7c9ca21d2f7078289fee07cb123828361e432e903f386bb392806b08b2156f4bc73e2ae6e928c2c)) A (A 56453)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T76 : B 13 10519170 :=
  (q (I 0x15459bc3ba0f8be64e57faf540bb409d9f15d18d363fbb98ce10fc2e9b6920059133447f1de207b71ee806781d2d3da517b4215d62d8ff46f1ae1473212a66f25153090c04fbbc5db7cdfcec0cf998715) (q (q (u C (u (O 0x6b66e8e037508493155352a6f78f583efc532f81c3bc64bd6ad464e3bf5b4c811895191a02391278ad9bc0e719f8d08ce1bd15322b302f4f0b99a1234f31a4a356c385e124d246d8f8b0bc28eeb77cf42b0) (q (C 2832) C C (u C (u (u (q D (u (q (K 0x2111732e014874c7d6ad56940e012356c8c315e93fbe372ed89f15d4dbbc7d107a710ff3f3) (F 0x4f4cc) (F 0xae9344a16f) (q (G 0x21264394) (G 0xdc9d23f) E (q E E (u (u F (u (O 0x655071c729fcb51d1790204158f549bb6285c4f54c2730917809b87354604e61abb8cc23ce0012fa07b5bcc4c0d8c7e10998440b680bbcdc4943b692f9983a409bf94b90be0dccf5fc02088cf20a19e9af0c2e57141d28a3b93418b1de7c26ea34b0649902f5c27d07efaf6efec568b371e26a8f6126bbfbfb1968ad3be7d1439ccb10fd23d61cd9e944d0397e66ba35c953e847a4d1940e265cf7449ca9878280db6c615d267e2690a) (O 0x166e5ab20c6e4c96d48413e2bfefaf0f2a22795cca5bef95d3e9082be09733275c142236f26783e6559e5a2090fc487def5a2f8567fa2d550c9e17686d458d0bad1b80780146576f415bfabc3ebefe2b078fc3bb9d6831b880))) E) E))) (L 0x35d0cee1431131013d3f311b6cb0789d2b74592b2fff069d6d94718c4863e0f096d1fea4b6e7a2ecdc6e80cac8fd6c344f633b310175)) D D) (H 0x8a4289b859e72ce24c20b2ad94f0a3)) D))))) (C 2310) C (I 0x3e618a120b9acf626ad5f4309094340dab0a4b20ec90996ba8aeea4c5e7a000523e1b33ba93469a157c81153ba944721f74f2a6)) (H 0x29c73b07a685cbaf3140ae29f22b5e1392d0fe7630646d0faad19fc7b1d370da47588bba223192402ca2415533eb658c3e284d3247425c118248a5afbbb1465c) (C 2293) (E 0x4b7693ff761d92fa801fde809165)) C (q C C (q (K 0x90837cdb12d5ee835c9818a715904da6365c104a488b6a543c254c66c02dae7094374e89c522f1d9f7784caf2c9f2a139703cdefd765827a29a0ff34f696935cedeeaeb1ef18ba233ed2673684ed566de8c0ad2ab7e483aef1a00a3aaa431e08292482b386d0066a2bc9813d154ca5d416bda83b72628fa24fa8698b5d5fec4d3d81c5bd3b8991d416480e23b9ae5705a6e02da24b199538b3e8bdb08dffc68604787bc247f1a57a815f223affd0f4decfbb051df733842c0e827631dda842930da5247baae2a8515f577b0972d91da51ea14e12175d36637fc34372c2c449e9e15d2e52b54899c1a9fc2f181a878dccf0627f34541f33a51a1bf) (J 0x467bc211bc804524e698322d4d38a3ee636a1d209fdff49a5291f01a14e882083942bb0ec95b83f4c2c4c4ba9ce54fd10fd70103a67c6491207c424fed4c056aba69d9e2267119f50dfd2de756f) C (J 0x1da2176d77ce6c946c39d492d4946d0e1db766805986e80804eede2be6d1d5c6050612917c68721b58a8e7c4c66457aeca0811c737420a3afdf0d12bc7020ccd0819d0834f3d70e9c302a16ce2cf697aacfee4b06544b)) (C 2293)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T77 : B 11 657448 :=
  (q (u C T76) (u (q (I 0x1704346cc33be500dec83cf933b575409af6ae7e4a20e099fe1adc96e96a5cd7e92bbbeb71ce82ca3f8a159cd60480d3e02787e7300b34f1a8d25c5f8aa9b9f3048f5fa0c0bf9ccdbf213b04b29c1acc5e2876128bbf3b4897913cc05fc312873579addf8c679b4d3383135341fb81bb5ed9d52601ca97a8a328c86aff6c8dd46fb68f83cea650a2454c3767155d4a8e205b43ebdc280a0791ff75a865a280acca9e29a30289d767fb672d69417dc02c8cea60778b2) (q (H 0x3611bbb70748240410a54a2c700aecb504cc324d52b453559991062f74005b0d7bdb9b6fbd24089) (J 0x14400a924980a8a6001722e6e32723b6014db8e0761918cb34415bbb35c7c3c19ad68551f0e49724c) C (q C C (u (u (q (K 0x52548b399c221e13ec95ba3478a93c12bf1ba19fd8a6bd66a096ace164e1248f4e26bab17beead4cc995415966e508c2766c99cf29faf62f6380674ce171ec3d560a44b81ddcdd8e4ee151870772d3c637cd3a0d59eed6e5142afa808bfe271c9ca1f4182d587198ecca7e2e1b3eede8f6e573eabc36ddd0c322aa0638b1372d2730a85697d26daab98c1e4e5cbdac52560bee5f86be1e6818f6b7a5a427358236f18e7d3a4b35626bb5355a8fc81193e05a1094a360598bfc49a16137517ae68368306eac3b8c692487331f09d662ea72b51830e5f9a84dd48636fe9ddf9284b0072e25a02e0186ecdf99125930fa9f0dc589f69602d0dc1e56bd719472308932fc796a7f796811e918) C C (K 0x8b6b82e875195660602ccc39e9f7dfc777260439a0e8ae30c363657e6946f47458740582a36ffd4e60bb7ab676b0cdc85241fcf7c10db30e58d2b423e7e5c6d680ac2e272b72a183066cd8e249f0428f2cbc88735e8842676fc8e8cdcfe9ed1ae65a168490fc9a2d928e3d15f812e6d952964c4c267ac3337a5)) (I 0x1f971a4fe0cffa9814d960c724f8fe390897117d51808086c2dd5d2e6649fb0304fa77e5941e6fb5a991218248cf839c588daca7a66c78c0086afe8e6b55c88e21ddc1b3b0a9cece017522040239103be9cf08a891659ddd9b4a88730a23ef02e603f582b31d3441cfcc3db0f7db1d979802f231cfcf413af0a69b0e45ff55b95b6ca3837458fcab80996504b386c35718d9)) C) C)) (C 2446) (I 0x1520a7dbca3c8b004255dffcab08573350686f7d2355e88cd9ae5b28b3920a42f513a2aa4eaaea5fedd658a149dd890a205a1c2a34098c2afbd393ba05997d9f898f35e98e3fdbad971fd1168e4219a0ba299a578e8958e80c08aa104512cf402d)) C) A (u C (q (H 0xc851ea6305bea0b6dca5dce96c834f291c108d204071e8b767a96587e236c679043290a4d77e94dac9f3abc05c9e1fc8a1ad138824789932af5e222211) (q (K 0x47e5266076dd6ab19e3025e924cd9580ac3baa74d46bbb5439a1658e074fdba7161fd676c0978328f7cda76013d0949232312b51d2121b312cdf7a2641937c66b2a654ca895d594c8c6d74963de2436cf1c93a94a15d47f8a291732b64d2cc777f63af233e632bcfb3ff4212ed5312364fe0c9eaef560cdf7f7fed1154b8b44834904906ad5cb6118e32768c0411644121a4e859169ececed2706892ee220b1b40f28105a7f376c3e72b8d4c1e334f74ebc21242a7e44a54bcc7fb9349c9e60e98e3ed2c1773bf91ec5ecaf8dfc7b44f) (K 0x6487985932f1e8bd0725e8f66a16952d96b0b0d47e0e91d327bdd34bfd8a543a552026b6ab78cff887fc92ec1f7c3ae6e5c349f01ea61dd57050daddd35d5141bc3fd15bf1ffbb47203b74bc6d90e354f69b2181df9ec95f923fc50d1ee3117099809db95ed3be3e733049ab26dab20c64257e58890ece0b477d0226085077672d87f30c166279e5401b9abe501ac6bef815a99431336d90b27278117c5563e9d2fbb188aeb2902c642e8bf8c93a3913e58d3ddd5e3a99b74f9f433dc2b409f11ec92c94ebefb0c3364) C (C 2293)) (C 2446) (H 0x36532fcd97a5dea5ba31626da602b4131e9df5b364bc50644642b759f023b))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T78 : B 25 176644100882963 :=
  (q (I 0x800635487ad30c9ca44979080a19b457985b42e4dbfc9df56b7) (E 2009) (I 0x334614553fe9995a8e0fa5ee015ddc064eb02545faa0f464e4b6687) (q (E 1458) (u (u F (u (G 0x1a12866) (q (u (u (I 0x23f1f990d2a1) (u (G 1736) (q (q (u H (u (u (u (M 0x801a4a5a25fd1fd0e6d3658e52730f84e5de0d5) (u I (u (u I (u (O 0x50d38652a7d6ebb9ac273af20dde9d65eb9bb8a625fb8ce49bc1331307712e95e6dd21de4640cc6778b79fe589d21e5b9935aa0f67db85741c1e2f65426a7edeea8d6310f) (q (S 0x1633761e347311edbeb977f655253f3e9abde890e31a7) J (N 0x19bcaba8c26f801723833810135b776a2cc2df7ee51143c6c5b0b5cb9f9d81ff) (q (P 0x2fcb757cc8ff2d70ffaf30ec358003220e0c6def0b78de7249c0db62617eb98f77c35030b9a59f63af6594618b1ce4c1305e3f8bd70fe596819c7e52650cd33fb354e63d8ac537) (P 0x7d81c68ad833f880a98d1ae881182b903e85395f5dd2373c97bd54040c2772b9cd58e29968028fdac4863680cca0f6cbc97c6f21bd800630ccc0ff624bae4a63769059) J (u J (q (P 0x51f61dffe28229b635ec5329d27273a95f51964b213c2e1da55ebcbcd1accc958ab4849ff9791f6e66543938f92579c766d99e13484f2cbebece120183619f3fad2961f310307) (J 1491) (P 0x1e39ac672ea77f02a7315f57f27794779a14aee2f89f9ee4c624235f3d02b5786d4d3f83ab3d377a5be64953b8a209af941d7add7044cf5a6e85d1e1912dd5e3fca31b2f4513611a) (O 0x1354af66bf65ec40adfe11c5400670781138))))))) I))) H) (M 0x1fd673754da00d62dc93863d84f2a9969c413163bd2c06322))) (K 0x5d7554444b062) G (L 0x844406cb69b5d8d4c133dda82ae78a4bf8359575fda7e6322e9ab8ad6b167304b637b3063540b56dbe4b15b)) (G 4789) (G 932) (G 3976)))) (F 2420)) F F (G 0x270a2d5)))) E) E (G 0x8097026)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T79 : B 13 10528808 :=
  (q (q C C (q (H 0x1d837b0488c9f67949a5a288d94002f371521e9d12f812d77d7e135bbe501f2e21517) (G 0x2c74caf76390c63d15154b18181c99aeb0ee676ad2d8fde5f6cc2ceeb0c1ed5197781266fa1b1a0) C (u C (u (q (K 0x275333e3dc07cc63359ae6f447eba8a8d0f7dee166055b8a77ae3687e4ce051a2f3c88c80f85b2db5b7b813f70f5392daf345dc033f7aa243ff62dedc320d6b20303ff5e3a335d2b951e164e0197f77e2e9a9a363a11a5b70085c17138200b18201abbb4ed00d9f9b37aec57682fe) C C (K 0x127417174d8249520ee1b4149335676143e5c18c7fab16da4ab45423d938790ee04d19fc645e9681588ce4e8b3a97ee9b9152a35adfba66cf4a74563a46aa1f8715dee1dc45131e3d973469eb427170925bfabbca64fac36d1b29d6a3c4ab223cb7a09bebe1b2fd4d0452be42eba7618bbe81a0c56ddfec64f6e55c369c5cd617d4d17c00c74a1afcb85da099525412efe671fa02c19c313000af90c42939272ccca57378451bcb7ecf8a924914bf7ea9db28e7b16127f0085a4c1026f1ae71d30f)) (E 0x867be3132bccdebeb833e94c462)))) (C 2293)) (q (q (u C (u (L 0x456ff117788b2ba56d36c0e05ad99ddd71366411292b57f4e674ed9ad4052872ede0fc3349d110c9dda935ab421d1fd5c5edbfe0e74b45fcdeecf752b72640f5ed858869e72a0944814bbe73a291215e850cb87c6380a95bdcd5786e245e8733d43fdceedb1633cc5daaba68ac5ad2ce3ff485bd2098e36f090254209e) (q (M 0x6f2fdab0fe6525572b50475d93d9ba7233c8a052f6bdfacc7e2f0a690d29087c9070b0f93c5f4269eb3ab4562402524a7e21d5ae42bd41f11067a5baff00e0f8b41b31e9ab722eb69f811cb9071b3ffbd5dc2753cb5805f9f74ec80ecc64162b8bdc7f9c32bcbb32ca3906a4bace19697d91f3a0fa825c045d343d2c9700cdb432dffaabe636a885c248eb7f465385ead52c1ade1d714a5d697ad012bcf73ef97e3ce002234baa93f6c296f39aa95d1df36e59081e79e72afce252293f7bd6fb27c74e63abdb2fb2849d96870e020e1d78aa5e583152e1b7545447a2f28f6b195cb7959704f4a3) C C (M 0x10ac96c755dced67b92322dc97cb860b025e3ad81ea0bdd4ba8e864fdcb4c09e7aa29e6a0a0b5ea71b3b6a2d007de99cb5c5a908e0130065327744a1fb749cde6758bfe5482ef8b2219b746a05b6f6568fe352c3ded727545120be0e223fac136866d86d8c112b0b3d9b9d5d946fe8125313c6b386cc2899024d3aee8ef7fdc1b8ee2902f61126933ce109c18d0b88a54a108b3071c6feb4e09be17cb66a442d3f3a776314fcf8c44d5810ac37fa7fdda6720c23df177ab)))) (D 0xc7520) C (G 0x293e7d59792ea0e4db76b357)) (G 0xd428b3c00ab520662167bc74d) (C 2293) (G 0x48f8bc8e6deed2c73a1485bfe78f5cf8a871fb656b098)) C (q C C (q (u C (u (E 0x4972f221d) (q (u (u (K 0x21aa7c5fa125c999181d3e654e37dd19ca1029658ecc767f014b343e2a0ac38401bc4a7ee02143adf019d500b96437e7582b854f9b3538d199f28f99138f277d0db52ea8d2f96123bbb06bd433564397007eb3b80ab675a764a992c9b5939807612b3c5770c2d48bba721a9) (u (q D (u (q (I 0x1cc5e45bcefb80c0f406edf951dd8f26a99a944db0fd0407dbc4338a399) (L 0xac7c1a311f6b3194c0e3c167531767b0d66c72de8a2c3628e452701b8a50e85afb5ec6897875f3f2135865a0e8266df76d31fc07762d296ad30997c3266705170fd76e4a6c5d0df35229bc17eb1009ca7c4c580076ad9db4cf41964d3f2cd999b00621558213b9b4c6f0638b5b8b3b5e75bf2a5504b7cd933a) (H 0x3a0b3410534f84640bb544) T78) (G 0x11836ff4ae37a67cc5977)) D D) (J 0x21fb106e2d72e06b7aaf22deac6c348e1abb643a95810b9ea87762e3a5c895765631c54e56547452faf31c75139452c67c603f23af79dee2386c633f114ba17f36d2fa5d3a59d0f2cc70d8011227))) (F 0x7ed0489322cb)) C C (J 0xb1586479d407ff0ebd907da73f2664d47144115f708bb8daa35789e5349238d217f372173c2bedf374859b2be297e7f2c9d262564700039117e7af783a662e861226f657ac7d686b92ff4028)))) (J 0xb3cc3b9f0327c71f909e41b8bc468ab5baa9146b47f2b89cf5985ba74c9f496ff82fbca9c64962472046027e13bc48e36f968470c61e78c7512439b74ea46ae913d48af3d7d930d489dce21b) C (J 0x75fb27d516edbff5495ee7aab646b69daa7645761c5abcbe786158e47ef302196303a8cb21ca34dd52b6110f986564ad325a0c65dd3c4c6afcce59b8fb564)) (C 8104)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T80 : B 14 42124178 :=
  (q (C 2293) C (q (u (u (D 0xa5d417) (q (u (u (L 0x11569dfff6f13332f63d111fb59786f0d7a1d1c6a9eb7ae87bafb6fad57e08553d3d1646f03146f4a7d8e5c5782a8ae76c9c155cceaa97230cd492d177fba83d3eebc71ea53095d674326e14fea6b78e5bcd984187f2be4765c55ee3fa9b0aa14f79f43427b4f2b7511e1d4ab3f03ecdc330c54f0ba) (u D (q D (u (L 0x3141e00dbd79eb34d64eaea8abff2e277a230cfb30a8fb0a23dc8e7e0f6e9c686131c4a91d9845ffb81e6f255d5c7b9b911dc994871e85cdd862a9dd8f9b666befc3eec59bf1fabcb9171db1188fa1546a621c873922d176fe0ef309faf6f021b02abd5b24321436c1832928616cba5c2f1c590e827285215413e79b5c263cdf2a1d5ca45f13b4c6acbd604f31953848274a230c6f2f2bf937d3780eaa2e6764d248acf5753cf153cc5b0bfa61e565a7dc7cfc80b54d17fa8677badde1b97ffa22523a2ca540f48d045a52abe8ee4ce32b52385) (H 0x13b65a89e95d061abdac99d0561455c3b03b0021a21d73d88370748c)) D D))) (G 0x217c36f86cdcb56273d1c5866666b6763e3)) C C (D 14401))) C) C (u C (u (D 65703) (q (u (u (K 0xc73a734f44b55bbcde52b8d3bc9eb6efe02642df2c872f57fc7b132362653bab9d309e79933c15155c3aae0b0c6c4e2c4f6538154ee39e9dadd6f31cd998353b06dec2718106babcfa29c627caf56808a4a8c52fb5fb4d00fe00e0e7541807c7e0be346b6d3fc14efca00208de54c688bc68288564c9a20cfee5284ac493d73a0bcb34f295a91f0b141dfd7b215b0117d32ba0d9c95aa9249f3) (u D (q D (u (q (J 0xcc5313f348d2e7eed97564561e05314fa4c6df2421b557b2f19512776ed790d8624e1ca0883604a99d4caa14aec57856c69807c0bf051279753566349a2462a30d74e532d62bb8d65b789da6a4a5ab40315fbe23f1710e05ba602008dd9147b6767b3bd0ce492a23a10a04ae2a32ea254365b1b26ac5bbe9292f77d3501c65fa25459c4ee127b471846c7c055251cd4beb32a52a0b102) (E 0x59461) (L 0x258a724cfd73af9aa4c2bf1cb7eefd3a5203c74c6a243eca099611ff1258ad540ff6f183ab56cf8553a36e14465dec09276f5fd0319d0aa65d20ba1d6c828e5b31cd104f16b8dab8e8e39cd79399cee721263ddd498f014e58afd941a55b83cbd31003d6c11440bae39a4680a75f402fa89ead0ef6e4d5d1bb1899061eace09a76f64e48c09d2b212cf27ca3bc23386ba39b9b836292705ec1a92329ed7c23e1b392836972830e34f543fc5c0750bff8adfb2cad29366fa6f778e10b941ac8ac3287a64444f83fbdc24032d) (E 0xb2059)) (J 0xac3e97326519ffe98a7d499fd2a3ea21a9d02d46509e8285536da6f6cf49d5b035e56287d6a55)) D D))) (I 0x8a42270fdabf7ef860f7f36316f01cbf5ccca44c39e1cfd7bb20781fa74f9c5ca2e16e47f0e7fc8d731aec5511e32449f230c6)) C C (F 0x3ff86ae5756c7888a8)))) (D 0xb8c6951b)) (G 0xa0a155d6f51c03158365e4d32cf36701539200a6c5abec3f442bc193bd71ca607cee64fb2e136b31e6fbef0a1ed1dc639e0f57ddab9be4d1c046740bbf7362545b9c27b3f21911c9e7bc9e3275b))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T81 : B 7 2571 :=
  (u (u (q (F 0x8e12a3a3483527d1eb5e7be1590490b9a9f9359149a61cd55019ee9391dc628677de34a784c252b54627d087b66fbbe18e3753cf) (u (q (E 0xd6476ffbef62a2b006e5c1aca) (I 0x13e59159d76cfee75a7ee17f5345c0123e579e8b6dd262cce293e9e63d3e98539e1a18d97c067d22801fce813a07deb01d909b56a3477bb026b2142994e9b3ed81d6b1f7f8faf83d76139ec8fd08851972491163d38b07e94dcd9776cf938376f2ee3bb427a528707591564a2b035f5f45701854cd178e9b6b351ab608fccb90d3369f632953b145aac8526f99ed7bc10cbc4ffcc5797f21bed0323a1feff88c3d3088899eb7f9633ed395198d988157bd703cec4156fcda32c6b9bf7084c8beba27387477a240dc8a363b4c46f7e818452becd748d5644011e06c7b880d2a09214a29aa7aef9a865165801c04bb595ea19a3d362cdb47e8eae017) A (u C (q (J 0x1959f06e5df2d82bc6ccfa29360b315e4ab8079f916093c53e3202975013867367430fbaf8212b85aa2f45d232c13fd0c4e7121b6eb618a8d8ac8ccae830c245e6491958bb298c526ebce2e124f98d3ab815c79b7fb1ecaf58adcf0d8320df7fc0b941b3a0c0) (G 0x3a7f05b3129ab0cf8ae08034fd4e9e3824d9a6463e66b81e9712b92a3243d38998b19babe7724fdf632c420e221c) (E 0x37b3ace8e38a0820f95384a7a0e319e25c3dadd704edeaa5d20ac719f121f2e84d5e635f0d40e769a4b76f875c894582bc74e08a4deed215a7e0d41b452c7) (G 0x1fac0d2a18989743ce639d6c04dd0c8f874becc22de42360a307a39f284fc24771a5a472a277c17f26eb8acdcb631e7c3ef5c0ba17a173fc48b80511cb6436f50bf6dd777a4666322e694d6397039b502e50b435f156df7d3915f120f0de24fa2f20b5b169ee16dd3b7c9ade5e6f740b2095b202c6055099bd4a4a7ff7442631920df38e81c01ddc0f6b79b9efd1623e47f8f96c5df29f537bebb9fe85e0230e92657)))) A) A (u A (q (G 0xae8185db61da77e62870b04a81864b34aeaf0698a124632697a5c35924d) (u (q (H 0x11e60d95bf2ae13c198d0985c876266034b847727aacad5593c2a558673ab77d1a6b3fa556899028eeb7d9a5b16a10738c0e7dd633efe894f25e130f2737ebc2c4b22e62b8bd0f160a339b02c5ef49ace3fa68765bd2882e8adb90aa0bb0efdeeef5a7bb173a148413e49802d1b6a29b521f85f5092a28d467ff9edf2751a67078491ab4a1e94e705aef9eb3904c0b28707f7cc1b755ad2eb0154dac265e9782c487f493a858c8031a00f08e8f80c1e2486886b194ee4d06675ea6b31cfc6512715cd2367fcac732a5c22672fb51f) (H 0x3f906e06348dcb5c4e558d7a1e05f5020e23daaa13f8) T80 (H 0x325d0f1f0aec352a0dd557096affe55120e915532d002ea37f2256c04ed1ef9800e6ff1f9ed8630ef75dabc47aa00558d40b9e1c5792c09564be723b6e5897c0d5f8361bb1f0ad37f03116a477bcc558daf8715e09000efa5ba5b957925887f205eeef21bab088bae1a5)) C) A (G 0x9c2b9f5581d8f902bd5cf1891b2ce3eec0735b4fbef7fe9aaf57dff7c403cf1386d2a22eee5abd55280dcd42bff158334529a4159480ef4665de713b4e218909357b35dc34bdd8fd07ac13bcf617e6defc98b0e2932bdc314533bcefabb814afadcba1d3a212204704220e5e2425e74cbfbb63eccb12bd95ee1c8aee433afa83c4960746f2971ba4fac0c996e45874e7bf3bcfcfe6c8d14476d387457deac9ba253092c98d7211dc50c636cba2f8e3c96bfe1d905c2d0a85bc23f78ad9aa2ea84ea17bbd50b7f24a1)))) A) (u A (q (A 2654) (u (q (F 0x329df8d9ce01dde6d3211f502ea5747c38a62afd54de2941d83e46d) (H 0x9dfc338b1076892529cc2c47574529c28a3918c6d34ed958a11642c29afa3e43b1b1ff6b0d0891b20a3da478e81c7be4751a3251013d5c2ca52387343229308ed0cceb88272a0c1dbfeee074248a37eaa38d9ca1207898db933487d2f9f60bae9732052a8b92c0b266aecb681374e3d6318811c0c87820b19c5af410262fc22b2da49427c3853c075ed5fd140b1a65790e2e8a5f72bec0e7ac6ca68b6a9b415092fb6f70e5d2976661d9828801e3ac5dbcc3e1fd4e8ad97b00b312e3139b1c5f76838dc6363e3df1f54dbc18cc5af43e) A (u C (q (q (q (K 0x6da3afbdf7070487a5e80ce7d43b25ad81419c2460046667da89c99271b8b3dd7dd63161ccd2b57c452325e4fac043fb2a7678c509baf650f4a26c2c3286da1b82cb) C (O 0x645ca0bfe3fa5146fb42efce88fb376a3dd9afacfa46cdbcfb0767e9b9b96ab4493e9f61bb545477bd8b53617e6fc751bd05c27df73925ab3e51f2f8f1bf26654d0b1d5cd8b7afea3e528c0816ed73eb2b26c2af87aba9991d6f9d26c62ee901c26c61672706a835e127418f5991ac2ff183606fa1b8ad1e24764b7b01da385b94ab560c8bd77748d3fc3796d3b5074481ca2ecf9a3ad158c0d5cc4d906b995aea9d5bd6c8837ed0a8502c49b3c22f2) (C 0x20030)) (J 0x3546cadd3312819cb300a93c4b58f4eec759f32f31c298a66b567cd2868ad305662afb647cf07cf1d6ae6ecdef192edb995ede220495baf752f38174cfeee152dccc5ffd3cd15127a38c208ba99ba7af60ff7fb906f8df82f81014d49da3d3084364efa706d21ef70e522ce7623b0f3c239cdb452a4fe50a08c08f3395e9a8ea721fcfdd06925e14f43dfc1fb09ae3d4e765695c2b9e1c13a449f05b7b2dea27cbf92512cb29eaa9fdaf0064b1fe3a64be995e3e958b684d4176de3d780165150a5a69bfe5e76a36cb3d7940085699ca4f1902c80e2d758c6c994af3dc19295d6c7af75a1) C (H 0x70d57d1f542bc44d945d62365a8f718c29fff2245b176bf4d243ea24093a6f6759a8050f4b546ea35759b02c44e76aea4f3)) (E 0x58c6ed109d879) (H 0x2aa8fa6d78d7e4f11830f2bb2dd6de2e4b367a9ec96e9dac0d35cf57e52578dbef16ca23802b1bb00398fc4209cf8504515512abf097ac120c5539506e5902bef22eb7a06e5c98031e925b) (D 0xf9683221b5)))) A) A (F 0x276353bb48db2f8e0dc38690540142e01cb49bac8c30dd277a23cc555bdedd098a9e8db5755bcb1c87a5a15d5d5681828233568e5460b39f6215e421da76deedfdaa1bb958b44031fdae3475585ff8746b6eab8ea655e35cc3c25f76ba2eb56fdb))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T82 : B 5 160 :=
  (q (q (F 0x203cba1186cbb4bbf1cfe17d651281fb6f53aa695) (u (G 0x4ddb88502a328e91dc83a78b8b41d04412d04ac9d43a6c6dbee271c635c45974b65c07c9e4dfa710cefe4815263a4cf9f59e02fcdfee613099a007787626d14949c68b36221b59cde8f9566269fd2b855a1a7509772d7726936d6ead367fc) (u A (q (C 0xa08760a) (u (q (F 0x3a3ba237e8007253c808a638476ed554b6d1d19e15cc9efef83fa) (u (q (G 0x3976aa68aef7c45daf538e1068685f724fd7548c2980fd3c5fe2404864bed11f1cf1ceca06197d367f0cabcb576d9555ede9a4547b92dd47d328d5417f9f2e1835347a7b3616c838da68130362d7ee55703570673c2d1a99c88aaf38716ba8a6) (D 0xc54b625) (I 0x1fc56f1c5e97fe9124c761b8c42ee66677a9017a5ff2ee0725b29e980b2ec50108294caee37d70913268fae85571739845ab38f5be29035ab02061c857048d2818e5c76f4def63d446b7edd7efc52444cf05ce3cf9aa99a6be2aa6e3a5c65bc9ea8f425fa599a7750275382b023cc1570fd782b2a3720e14122767911e578f85a98b20467dbb2728f032aac58c4a89cd6fbcfea34cf9132cc5f5dc517a6e159722575b25dbb56765a49a2400b25a24af16ce678b46c53f0b057ae3899cacca873965d5b11d63790ffc1dc66785b81f3bd6fa0133f03021aa61bf564cfa9fee21717849) (G 0xa9303aba5b8e280c6f36023a0f7b8f4ac79272ab9d066f23b4e7305deece68befd86482af1f327ed8c68a6faeaf57afd0ecbc6b5473ce4399ea299)) C) A (H 0x14bbfe5467e4a3eab05c9a8da19e7d781cc26cca700f2a26ea8946485c8e75afc0119ffab2e88598bb8082e885715b0672f6fc8da9111f127ca1471c5a78fdfb5cf2877598d0e8715261b50469c06f59e1fa1c380079df7ac581139f5fe20e1f5d981866bd6d6388023baa8310ed405fc313db82295d2fc63055c3ec131c738f918b06fb38b6b00d0ec810c3a9a679b8623cd88e7fe16739236b518b2d09f33f75ccd2dab6baf06163e8ecf28cbf7f655e2bfff68221ee3ff3d8421dbbef2b110f150a2be242d389f742f81dedb785c979b24c38ba3b09e85b97678f436095a7f01bd812e4e41a98326510a69ed35c092a02b3b0d72f52d22869b2d6b4a95106446a48973ae4c3146206109a82a2)) A) A (E 0x16f57965c1ccb4cbc92ac0e2d4cf13c382c043a3c207cd74f421f03c6b8eb4f13a9de1ca2c543bcaee22dc876bfc6c2286bd7b6b9ce42ac1764479811db85ac72d0fdd1ea88ab9e3f)))) A A) (A 25434) (q (u (u (C 0x26e57e) (q A A (u T77 A) A)) (A 23811)) A (u (G 0x8cb1debc65f98f6388d66c1cf76e06b075f085a59f3ecd6d09deb89ad52f56517ff59403696b57bf436dbbb392e10ef20510aa70079621b59e5207e6de98e82c1dabd79db) (u (q (u A (q A A (u T79 C) A)) (E 0x55ac84cacdb7b35f3a299bbda8d4d9e0385cef16f5) A (F 0x49464e1e61568d96c06aec3901be1aaa450)) (J 0x7fe1f8f48cb70cb98470d3faceeb7532073a2a97260193de0b60e365e17ca3fb4f78eca43f4db22378e358c3b5bfec1fe9e85754b99f0c904b3f384674cb1c95f62a6824837e77b1483ec9ea24d63b0a09206a93f1dc344a80e6c79e84756dda7c25bb6ecb07931fcfc569cdeeea516255248dc1933b35d4aa18d2ffd797dbb01b21f67f15440d4cbf8f3f0ff850eda8945aba004c5ef44d686c8b47d6eb726ddb536ec5d8a4ec2005ca97231c5382af167adf8f2440cfdd41196215d545cbe0d4cda1c19831e79a9d13d7a6bf57de7054aa4b1e12c84b14e8ac8ed9c078ffcc5051b807af30a65970e198b9bcc9ec99b3130c5230cd982452194c60eec3a1584c93d087f0b8e9789ae3526ecb132d5624))) T81) (F 0x9b44a2761e4510d6566bdf74bec057f8edfafda947ce))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T83 : B 13 10561582 :=
  (q (q (C 2293) (q (N 0x55985894ae6b92b94cd545649ccd4bda881df818ea78347ebd449aa0ec228610fadbfa14ec3134c0a416518a46a78b9d72db4dd0a25664038418404a8c90caf997d82082ead4aed0756486e08a7fa9a85e82cfeb2d5f0480b153e12a1e8aa74f723058d1971013797fb71be4e098003fd113b2bfc4c1f6131fc949e8ed8f7fa1e5dfa98aa2f468dde6751976f) (F 0xc647b2a4) C (u C (u C (q C (u (u (G 0x3392c5c3e4) (u (q D (u (F 0x5e6b90d1d1c3) (q (G 0x634032f93cd8d0c32c6ef806764126457c666) (L 0x3d0d2592254b520901acb114ea3d01e4f0fda447abd0e1e235fa68b34b3f2b29b920a3d593c07f555edec7d47983157f757ad2e7dcb2b3215ecfc3256036fc60c0cdb82feeefb25a0f7b4b537425f0c6336aa87f006) (H 0x59f3ae468da3ff) (q (I 0xa3e2ce37cfe6eb2dc) (F 0x32267) (H 0x3c5d0336a8172fa) (q (J 0x55115478dca13e17d732b0428) (S 0x70e18e759e27ef9495d33e159f7772658e01802159414d4d17856344cfe002d7fcdbd3a7bffe5417a4c6b60721a30da413fc0333fa5e1e40090f1c6ccb06f63ee16f4a4b001e3e9ed60ab8e0a1f490e5bd668cf261c65768f596efec7db8db8b0af6ca196276baae486412423644755a2a7761fae1cf2285a9acd07896d4bf94948c82ab56239fefcd01fdfc213) E (H 0x24f7b4d42f))))) D D) (I 0x4cfe5a4c8620609b42d3f638e500956713e2e670a9c282d1f43cb0c694175ee45f71402))) (C 2832)) C C)))) C (H 0x599e517a856abe3cd236cf83d3beaaecd6d0ccbbf9156f905ecf670da9044c4a809f0fc45e)) (F 0x1abaf191d284) (J 0x33d1c6f94d4089ee65ee8972f08eeae7d50a42b2444b94d2b78a8a5338fa57ba0abdb756298a306dfac9d61309cafd386789eb0f92a7a67377f60e06a7b730eb1be288) (q (E 0x497ad55746ac3c80a7d7) (q (K 0x1eb21eaabd21b7a37efbf0e6576910a337b86d5d063b73641701dd4217cd71b22424be957d0ba671c6f7a73a88d2fb05fce82b4415e990a24ab) (I 0x8d5482bd2aee133bd042c4cc6a7dd099f63c56a6e4bb78b056b90a1e83937c6e5e76b251992d836e39142bb3fa) C (u C (u (C 4249) (q (H 0x149ec3f5c7b6b70e8109c30770b7a8648e61b8) C C (u C (u (u (E 78787) (q (N 0x43ad45d4c2e92e2ae3fd75e9bd32fc0051b23f8bccc96da2445c9120946a7c67208fe02979e4a3881087d7ada60125ee6946d4833682dac8df8774cb1fd3dbee75a472dcdb5a333545a01218f2047ecaec7e9ecad31d533253ee1ce69d7d2) D D (u (E 0xd4ea6e) (q (q (E 2009) (q (F 13173) E (u E (u (u (q (H 0xceb24d473b) F F (u (F 2420) (u (u (q (H 0x47701d) (O 0xba2589538f4cb532808db5c76c962919e4bd2f2e5fea4119ef5baf7fae146dcd3db1324dd1c05f01f25040c098903f9f3bc786529388c0b5e2a1dc406db76ca27a2737ed71d1fe725d0a4a4997026f1839e42f65538780e48d42bf4dbd50c5586478be76979f2d46460aa) G (R 0x1f97cec1cb0cf914fa8802827218e2abdbaf50f9304086086e24d33eb43ec84b8c8334d88fd6e98e9dd02655466925e2830b80a4837c0c4a53acba0774a5e277)) (J 0x108e2ae8491e358)) (G 2083)))) (F 17742)) F)) (E 1458)) E (E 2009)) (E 1828) (H 0x1a263be7744e2964463560d50b) (J 0xda8176f135fe3a03b2743a1d855b2baf454e8))))) D)))))) C (C 9494)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T84 : B 5 161 :=
  (q (q (I 0x820fb2315c998fee06c9ceb37ac2b8976a327b476db755b1fee985180c6183641a15c049284ca995a036b3f6afe8724641a553a7f9b1825f8f629bf38e0920e148ca471fecbd9650880b43e46cf6de1780f3d2dbce199a6adf03e4f08b64d4d596ecd53940d01b86246612c12bd931888593da7) A (u A (u (q (u A (q (M 0x1b3dbbbbc93066b3bd0431217d3f5f61e7d239613bab3d52773a60ae87e629e0b6e0991b5bfd3ef9b0b7d537801495c669d0054eed12c7d82e23d82490182a992f15562c5d9be03cdb2b4322808ed149cfe0a65baad37da14641fc) (O 0x25f30e6c247fb18b6e746aa2a57b1af709e3529fd9a9b5cd7924233eca943dc646f3a1f5b2bf95784bd82d8ba958d0bd310726297936ef25483055b6655bf560d2e4bd40add3c395c03fcda16786c8a9845f006162e3fe151bb12b8f4350ad2bd8d9a6b5d4dd3de066bdbced26b74722a6d30e7a1c090f6c9289919460432e0ba0186c8e7f5cf2d8eda91f6bc00634b7f04ad2e85128ce8caa7e5215ae7daba533e70d875b21e44a3a7627153dde8e85e390ddc1c012b261bf9c4700a78b15e958eb6035384d630304844f3440af1f509c9356b2cb84ca31dfd49792e39b3b6c1bb775a9079b3f14e8f9b9dc22da87018991a1c9ef7ab858) A (u C T83))) (L 0x339bf97b052bd9e9db5f187ccea661a935f4fdd8a1d8be4007d89324c7cc8a40df1c53219d8a1024d548b49f322ba7c4f0afb1cc75e3f904f536e9147e7378dce8fe1b6d3f9eb7ffa4c153eb98cc58d80dababb0f1f61cab9a4379bfbb55db8d0077a37e39f25c6a6c986161a7b17d5bb373dc6b95f46281c02c0c68fc9a50cda389d65001a9d9caef0096b8089b11a8654e5) A (G 0x7a7d8e200d5d7dec5622c60b76769215ff84b880e5353f26bbfc13a53024d4b02231365cb9ce15a59bfcffe2012444312d9e94da62ad04a5eb1c8dc0bf8f439a4f66b748)) A)) (J 0x303f3738abe28ed833b442e5eea839dce4996f60807d1ca3f2fad533216a51f6037b72ad64d0b103b725b15690bd988fbd6a923c0c650a7ddf5f91c8f96de78a5d0cdaa35174)) (J 0x363d8f4c1ee1fd87671b370c28e8b7c284e0dd8462746dca54112b4bb53b299130bda321f867ceb5c0f0e385de5bb5223a6e9631d181701c2ac2cc96d26625fb4af434e61a61aa5799b5efd3dc98dae77b22274f14a10e633635af529eeb8f1f99263e0f28b8106f9ab1832b1a6d4ddf52d9b620851a0e1356f4ece34c81c85860999b9270b9df97bc9a1d2fb0d31f3a328af6d4b7377a291756b49db75293c0675a775d996310c9788fa19a62ffbb53e6d21ac2a10726bd6fcf6693ab693feb6084a434c40fd71137b9180a9c30) (C 0x720dcf32) (q (C 0x42f33a5bb751d9359500) A (u (u (q (E 0x40982b89d08eb7d29f1c4fb1d8733e0e6c679a06248a6a8e2b65f2ff8d2791971233382fcf089394b63c2af05642) A (u A (q (u (q (C 2446) (I 0x11cfa755ad5cde7b202b995eec662cb95cf91cc5d3168cdc8efee53ac158bfa56dd5d6a26b1b8712a0723d58578af7a9ca341) (C 2446) (q (E 0x2e239a2f75c77539cc3ca211dc3e103b8) (C 2293) (q C C (u (u (q C C (u (G 0x2c88a05f3b3f04b0aca0d28568fa79ea8cbbf0f0526d36778b64f) (u (D 2690) (u (q D (u (E 0xc4d06628) (q (E 0x6b085) (q (E 2009) (N 0x120879425531cc2e8bf237b1bb368ed7acdf51e81186e199e49351442cd7c811ff41f7eb2170755a84cd66d7d1e0b798cc6b61dd10c6b6b865218c17013bf09b5c5a187236c70533de1d89f7852c00c9bd7e219fff3e606e2e4119e7b9b7e0a6ba202aba8c38a50abcc35a6ebd93c0007a2c757ac762a01fa3f4c96eab2765eefdc48a5c11d1367f2ae417fef6f0a576b9743dd833db6d6a01d602111a544c2913fea0fa6bdc2a9aa295f9f774983780f8) E (N 0x26eb392e9fc163df93fab6a905e7890a597cb5240672d2c8d64182175c1527ca7a44734a8f250d141b5d5c72940a9405c474c19bf64c38e9e4c20a44b2a25799ede1abe41e265f5187caad9d304459510222849bdb82d9e6136786497a2404ad2534e16911f0e853c2d581a949af80235eb)) (E 0x314482) (F 0x256649d036))) D D) (F 0xf75f9f722a5d9b4906c9d448)))) C) C) C) C) (D 0x9d77a7d023))) C) A (E 0x7a9cbf25177e05c3713c06b45abbc3277f4b56c3b865ebecaeb2eb994aef1687a9a77521373ac13110133c94fe18d5c8f735e8c71c743f59f0d1d4) (H 0x8b1b6e2651c03b38474eb449153845cdde95c2dab10a0332c5ee37824ca1e9dc318245b2a17b0c22a9a11d42ba5))) (C 0xfff4f3a)) A) (G 0x394de91a050f110e879f4a9d3aebdc63869b7818abbad9e98f288a1dfe0b1efb5fc219bb56d11ed1a4537daa7b355f93b7aeb8d67f8380e2c22befa2a1e60abda353e853d061447ab8cdcc8674cfa4de0c839a98d2422d2b98f8502da17a8f4b32f947ba86cd68c5ec5240b0721d996005da1366fb39e839bfc3e8a65f860b7efd8aa7fcc7f34762a)) (E 0xa63b7882acc3855822cc2926366c3d5f8bf58aa80e13fd21384957b05a5534f5edebe8130ee3df41)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T85 : B 5 170 :=
  (q (q (u (J 0x675443ef686cfe13df858f3f360d3ed14930b2f3e02c76eac2768815d31e469970880ba3fe945cf5a905e6aaff7fe62885) (u (q (u A (q (K 0x965a3697348f49a24a5e6956d83917a010c825488056da1c5e823c8d869e7f315bc16d84e18d44ee991772609289a987a1c70422df85619843c81723b795f0d309c7e3ede502c5945ffb9b2) (H 0x665f193800099e8a2e1ec73e3f17f6f496d44dbe11b5a7af9cbca30c5497f79cb6027e1996b794ae5065daa7f23a781a95df6d8848a714cfa1747ad2d1b56c459b49565e89e85fd78d99c2aded77517d06b1d3c67924ca19f569abd0e6fb2fec4c46710c306b5b8cf5133e9d2e955c173df146f002288e62b2fc1c5d0713d860c) A (J 0xe78d03f55688e97b64af5113132b7f01015d408379dce981cf14b13aff83a1d060e4c4febe16af139c13699b9ee7bb3526b2816082635fc7f3bb35f8aa2d892bb935ce3296c8329e020fc92b3d875afd7e63fed829378ce48092245a15f8bce2be0ef43f7d499517b3120ac5638718a55cf496e462d2cddbdef93e2c2dbe34bab23a461b5eb25048bc63e9092fd7302dff6ab06db02a47cf39f3c5170b909c714d68ec83539bbaa6c749067e7b666cabd7474e785f36461e6f26bc1774824297b4ce6d71a41a8c5104d86792adce049944eead216cd3060ce59c6a96bed1a202ff7ccbb58d4c2bb907a47e0))) (F 0x29dda3cfaf7ac6e6e41643d27ad2781a4d7474a345f) A (H 0x5355139da6349b852c54edf64984441ae2b546ef53c68e582c28abbbcd3cf4ac4)) (G 0x64a29969bc203f81ab825d66bf0de3595f4c02edea728aa1e88c3681d6bf586df240b5ac8897be113d3320c10caa95c4d7afab39d4a855f1ec8118d708dbbd))) (u (u (q (E 0x79564fb31170) (G 0x5bb2b8c5024981a4c2abbef1388153901711968cabe9f19649f4181f6f1e0ef35008ae7b9b3c13a8528491233fc8dce54537e473477c44f4e4e4413a68447b3dc3a16aa8ba9e3d37b5996c5) A (u A (q (C 0x7b2704228d) (K 0x9726318ee909d8208e02806a0dbe94360e8cd2ad65a2e670f63731105cbe2c5a46703747084d32f4f5de4c932b977454fa58228cb1d890db96f092f69e19bee24a53a72e36b458e1bce9853a7dc53ca7ce94fa1b01359d4b20c092be387818ac90d28c8df8faa9b8d54961ae929a1ea587901d9a61a6faa9ce724cdec7e85e805babf0419d6efb239939c08a84a37e04ea97ade02544639c70accbcaf5f295ba72c078c3ae786c3e640350bcc8605b14c4f589c2f2404bff8a39492a60cc323f526f3c7bdf6877c3a524d839896ac4364dd892813ecf1ae1a19f1124c435aa641784d78fd5b22401bde768bd5fbb4fbcdc8529196c7af71081bc469ae28f6e2110d) A (I 0x4284fbf67d2e70e3515803c166db19aeb12035b0d754126c45d7215e69d7fe9df176368fa117920b8db7bd6c184b8fcf6bbbebdb55ba6a94fc3989c9d2fee1c393c3d56b041294543c5dd40acc428bad9cdc6ad3a21771a0f945cd8c9116ada0b4055c9537482104843897405e85090bfd9da5f5039aedd9b2fba3bb64b630f86d39be9cc8082aee008369dc5099b35d1da364d05bc865f851b7981fb15abd7aa06376d57a8f446ebead2e99c9c285416d87494c4b7ac783cf033ef2ccd7ddaa3b1860e353b053386f66e8953ea0a2f592de1ba916830ad1d66f7348cd9a736759d0b4287d48300dee19c3c4fa613f892aa0d)))) (F 0x483e99854431445b9c485cfb1d2660514c34c1b0)) (J 0x17608e4f188edcce34a45cb6a94b9aee92a0c695bc56277fc18b8261d1c8dc21245fc65424ba78e4a44cef52e898882b7237eafbba6ddccd431956eb1d720c668a8a1e97c727d1b3af21ef2d4a573ffd14f35d77da15b1eec201985ebf8490172030270a4b570dcffc61b4942232a7c9328e4f4cec32045727dac7c70c)) A A) (A 25434) (D 0xd9cdb46853231ee33dcb6623d2a8) (K 0xbd69ef0d39567c3d4c745a760b671c2813fbe6e9eeb77e5c2e9a08ba80d2cf84d68874c42939e2eaa18ef9f391bacfd6a8f2f4c97d0cff12fce350e992e817f6e8a1b7aa3dcc30a286667bf))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T86 : B 9 44408 :=
  (q (u A (q (E 0x5786bb49b79e9031a49a4) A (u C (q (C 0x33f3ff15f) (q (q (G 0x13318b5b066aa637f8cfc9ae04f9ddf6f9f2b2820903c20f5c7dc05c849) (L 0x266f6b7dc665f56f0fcdd8e8280dc45b4bfc51e755c961e8ef67d54ea054a726aa1fe7361c2c22be) C (u C (u (q (u (u (u (J 0x4686bca19dfb1f5829d026bea53f32453a62fd3cb9d506b3603bd96bc7abe6a47) (q (J 0x29aa94f4951bcaa76e3397a2f68ddd02cf5be44ed59b17063daa115bc1da342fe5745e67f7a453ad6fd4eb3bb2eaf5d4651b359aad37f61a) D D (P 0x3558076c9e0798083dde0bfcbefb51d05af73cbdcfa33e6b5f0bd1a2a68bdf3664b7273577fd3169622f712314582a03db5c710172cb82ddc98ffbfbc389a1e588bbf4d774a417d0739eedf52123b184707b0d7d6ec312e7048cb4b8a350d03560262e51a512487e56631cc54da4d4d5f996059cfbc0791482e77c2746bdd611a8c984877cd2f569cc7c8b457a193451001f6ec22704f35419))) D) (C 12184)) C C (u (K 0xfd477cbd7205d37cda87b23111d080f326b29e7943e0b05eb346079686a231f8b524c5b3d134a6f505106a82419d3a8f05aeeb64be6b81d8d1cca8b204ee9ea161d0f3513c735c166ea82b025e157d465488ba56a6b2060fff9f37164453549ad) (O 0x1118cde99fe77600e47c13d246c156b56b96b73a1cb03d0c19fd65d0c3743729d5bd1c357d8ee8c1de04783d025276080228a7f6d35eb930061ddf0125c663bbc7d1676750fa95785f4bf50955d30bd99532b6a3457ebac6fc779090ccb838ad4a17b74b27855a02028216c3c25a1d3c100dfb0ddba59d5739f209552ae789f63b5daefc41408e3728dc3ffc0bca6c8fd41b9ff702d023fcbc53cb2c0afc577b7c5be9888b1eec5b1f4d0dd0436))) (F 0x16a7caecfdc7934aa9)))) (C 2293) (J 0x4544ef0ba8fa055fc188e6a2daa7f86ca70d5e3ab2e03a852b830aa4346320bfdd767eccde423) (C 2293)) C (C 2446))) (H 0x9156c3fe80162f31b65f70b569312568ca2eb57a2d3e9d2ab1))) (u (q (A 3161) A (u C (q (O 0x7df8da8d2cdc595258cb36895f477c9750a7b6db216a8aefc4600be8fd0d60f6eb23a5da28437abc9fe77253d8133464e75f87945a3f5abc77ff01916d62eeeb1088f3a80109d991adab988d5522d46ea97d54c39f7f8ff6053290b95cb9a2cb407039229757968afafed24801b10c98c7e7fb26bdfe2b9c98b7486adece0e21a3a38d30b432af0104026304f4b6a81e9e9b2c34f7f328aa87daf11795cec9e00e9cb11df4de51240695dd8fe3c9e41de4444770666489916228f576e0a9927c101bf2ae868b349dafd98aaea8e4b8ca60f639ce214cbdd3ba9b765f974d3937694) (C 2446) (I 0x1a455cf2298510967bf46eb3145ee3d8c40f50ea1309d11288e3e10c3a7d483cf3d9a4daf8338a2384279de3c454d9fdfd17e91482fbc89f016862164977fa13374cae78b86a7a5be025391771d554fa72af63e3031338c4fe5b32ad37c2ff00d03b9a51a99306eeadabf559bc5c3552c372) (E 0x3f7f7da7a2ed4b1))) (D 0x33c4dc4a6)) A) A (G 0xc91eca491143ce113cddc0eac8ece7fd0f9))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T87 : B 7 2813 :=
  (u (u (q A A (u (q (u (q (F 0x4e5a30a0d44509674fb) (G 0x145d672e1d596411f58035982a4673) (C 2446) (q (I 0x6d55e8919c74aa8489a2a2c8735a371b1067232adac887e8ca8f2e6a0b61aa0a84358ecd7687db122ae394df87d146117e97ae0aafe8ea3e9df06cb7c628d) (C 0x411bf) (C 2293) (q (C 2310) C (C 2310) (u (u (q (u (u (D 2690) (u (D 2913) (q (F 0x8b4bea3e5a2ae) D D (u (q (E 3976) E (F 0x17f800e) (q (E 17236) (H 0x861301f3eaf4a64a3) E (q E E (u (u F (u (q F (u (u (G 4082) (u (G 87293) (q (q (u H (u H (u (u (u (u (I 3189) (u I (u (I 0x33ff7) (q (J 0x42893f2) J (q (T 0x2ecde7f1ee278fc1830cdee97bd935801d7393ac2d26c781353113f1ff2face0b7c65a34d180f70c4282ef14ba51969b53b480985ba1f3a3e68b52de3a4d7d1f6aa3f4b565a2c138a897b1daeda6766870a395dec1a1) J (J 29921) (u (q (T 0xbbcf5c15f341e07803e7a8a80de23622839709576b20198ec3df42a9f0a8ae81c4c686cac9221ebd9a7780da87012b55b3af07fbc55f5aadc1eb03b1892d58536505) (J 1491) (J 1491) (V 0x58279d53ae7d3fae0fc1188aa76d8a19560cf2b66dc9a39e1ee31bd89f9d60eca1bfeee719cec2073c3c06b8b5d82e74a2ce2a350befaef8d5cd004ebccf4596ca8d599fc192395)) J)) (J 0x1c333))))) I) (P 0xdd250811b56ac322317d86eb288acbbe5ddaa4c052)) H))) (G 1497) G (H 5152)) (H 0x612bf) (H 41215) (G 0x38fa1)))) (F 2420)) F F) (F 17626))) E) E))) (E 0xc3ac1))))) (C 2832)) C C (E 0x1bbe13db)) (C 3074)) C)))) C) A (A 3161) (M 0xb05b327f48eca8f94cd954f845ac72761d8b728c94c75545ebbabfcd383508c7fb25e9e25e45634de319516d25c0a16)) A) A) A) (A 0xbd68e84))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T88 : B 4 43 :=
  (q (G 0xe652c86ddd01b1b8e2c9a2703d589324d6d2b1fdb1e099a17bc36f759a91bae670e32a12321c0d9fadf44504c9aefaabf307c0a13db3f2ab52b24b613ec) (q (K 0xcc98368933cf6c75c53e0ec16efed4a16d2f1df1024a3f2fde97554ab88f59843e366685f140) (q (I 0x48a44121d30f59431156db675506498c9ae347992acecf49abfcfc86fcc40331c3608de5652994c626427a0b9676e47656e) (u (u A (q (H 0x8b2920119d5b2ba9ab3574f46114cd0915d8239cb2d1ee9c3e2309346a50ca) (A 2654) A (u A (q (u (q (N 0x23bf2ca2c6bc10df0a30baf681e8a54ac1f91482a8efa496c03040f1a77d10dd2076aa701606d15e7ec783780ab6cd24f2f99ade72784e1b38d9a993d9e8d59817f816c5202cd2be5125fa5323397bf5bdb187910340632cf07c7075e13eaa88b677a821418931713b426b49abbc922196fd17fcd5d9c8a64238ecacdaded8182573adf1b855e5abf9d98b1264db7aacb311d0db) (C 2446) (N 0x1a750ea064336db135895243afa73476c7d108642ee6d08974d03b1eccb65a9bb1da4f6027f015868f0c29da30d888b6a54ca4defc12a6da971478657e05f1a15474397f8e29a6f512178ab4a98dc88af5c3e21c96d3f80c07a5f344fee241499805bf9403ae8d252611d0475a038f995b1c67d96264de8baa81a697f05c9b150f1f1b691b89a944cbefd835502d3d0003c443e3) (E 0x4c78042bf557)) C) A (C 0x4998c3f038) (G 0x3ff3b87757bd7ed164fa48d3eeb83a5cb5f88b3c8da82b5c380ad5647349))))) A) A (u A (u T86 (q A A (u (q (u (q (H 0x24f527884b6307f65efabbf42e4099a866b93a52c) (N 0xff9a0c927e023bbf454dfd2c713add0e5d6a29dc45bb65d74de661f4b46ee1feca89e6776f1b91e72343e98888903bd89e7cc7b271eb22746f3710f7a44c87d4207f6788b7f139d3a0d87b1b8311a4a9cbcd18b7404c2c87c9472592b6907fc970572cfbafadcef9a666fd28b3c0d79dd5e1) C (O 0x1118a3ff868a5def5e46ca677e93e260e7cdcddb7facfb0ad28c090b394ca4d2e28e0bc08ee77005c9d2ca7cc569dde281546f0d051c886731736bc3f4ccda072449efe94cf1314a25343bc5ac0d2f07bd5d1c1c2896f12e48effa36968afe6d101be319cf1f929ca3d42531d9ee1aa319407a964e61b8694ef6a058a02f7621939f8a437072c77035d25f28ddbc2ea5900120b55fb74d52a0ad239ef4b09cfb58a4f21f71bd4bc0a24bced058ba736ecb9e857e658595386ad805b4fb9143d05f34df07a45900cbbf46273af003f0fa63d09f8798c95dfa0683)) C) A (C 0x293b6) (G 0x55e10a8c509cdd4530f53fcec4c7f94c7812ba9293256d5e44b56b282097ea9df0881)) A) A)))) A (C 0x2d12d04)) A (q (q A (u (G 0xa694aa3224d33bd58afde54d3493e67603fadfabba055db2325fb0a9b5817d76432bb2b6ba2eb3a1f1280adf0c72aaa6865e9da9744fc53f1470) (u (L 0x39297e006993f94f1d691d5f231d9a5c8cdb9ae931008f3fbe6d896d258932e06909649aabc8e928fb098f3a74ddf06d7f5baad903e7e870cbfa2a382bd3bfa02c41eedd483d10a4bdfb717debce3bc75bcaf8534114746aa7801698cfb46bd405ddc207d0638995d6dc88db961a1213263b8762d19a856a868284152ce590838ed3d1ae848deb2c8a9abc93f1ad8ec4801978495dede1fb6e7a541766238902aedf67acd4430601ab33f2a053cf856ff540bbd775ca2d477b14b704afd105fd5e081c89014d91e3b01f145b51664863cfb099b1901297478061f6c17be6939fdae1c395b40a5a8a711ac55df45cdf5a9b18e04ae37e61a46e4e3e973f547c6d0a) (J 0x2db3c3c828ec65cbfc39b0383aac7c4950836a658ddb67650a609d370b9f013430e5da5d4ece992e03b1ca6e52966dce3e34fafd32a70a9bbbb212b9dda7069a3d52d147789cd6c36c5a11e3d15b92abd57e9bd27bd19d46aabfe8b6864f77fb831fdb))) A A) A (C 0x7e61a67312dde462a8d8dc) (q A T87 A A)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T89 : B 3 10 :=
  (q (q T82 T84 A (q A A (q (u (u A (q (O 0xc80f786e921312118dc9c7f6951d03606759f8a6e32a09b2ce21ea7577e169f9b8c0d4c16443bff9679b54cf346d5794341f4d647ed7bf53efc2d177d679aad9bd2000996d5180b7658df6ff9e6817349f267503e8c1a2cd5322f19b8ca1d4a9f0d7811fa7ef3442b6cd74eba02cb4d37f9ed1f772b94507f5cba2f7e1fc3931d8d1766291eea6621014ac9378f8e60ce221d80d2a8aea20ce7d96b298f4cf403a158f2dd4ba7fd05e083a3c01d36dac320950e097975b9b441f206b) (K 0x49e9f28915261e13d9af68bd193f7d71ea9c3d0971cb2c2fd75a67584ec149ece6bdfd74b6dfce6c1f331c80fba815c85f4de6eb47a65e3918bc543af5cde68063c7b2d33f6affe2b0a773c6e6b2402a14d1fbb94e41a55b4244e2c00753af7ae0adc5a) A (I 0x13610b56d6832e349a88e7cc6992d82a7637f45c5e47ef6a97d7cbd39cfeaba5c17d8ec11baebea7fa04eb40952b3f9ced5095a5cf155a42bc6160796dabf37580ccdc5e7b0a3b8e2f6ac867507ef5542b94f233da4eb3f4b20d56d5d246df8d951785c83f20f195c4f688a6f6922c9))) A) A A A) (A 2654))) (q A (q (E 0x38ad98892c681c3d4c0e00e8350c2e7d9fb5502989dc7a5926fb68d089d) A (q (A 25704) (L 0x1815fa577f28ea6faf09250f9b12d865d21a74fc48de8b971ca3335b1fce7aab7f43f721b421774162182788a1b9f63c3c9d9cb5a60198afca3ca36fae8c5583f8c5a8c859cd7879705bbb18fb500c99f5128b626ab69f9c625130dcca04f46d6495d9731b761e9cddf9462c7db7eddc6a64e81ab5d15d21e2d146849563da328ffce51a63472fcbc554b346200f809b5792fce5b2fde982151e8a4c77b3fe9be5e0b2a2d2fc7f441e109c0989a8be70e7d1f95c678070adf5c8cb7eeb2328555a0c721f3efb9a8dcfbbdba00e3edb20553ce24bedd20c73fc26a2ccff49e1a020b45cbea48c3e8b1eb7c3186d8cde55d9ada09c160675a5d22d8c53746f2b9aff4184eb01d718978e1483f5a499ce5b1517854a2e7e13124e79aa45eea13) A (K 0x18625ca011c039ddfb9336efd470948df76b5286c4aa9d36be73940a15fa2cec643ecb960ac26d559332ce347d89d3cb1a9bdc83bf54c2a4b2447c52399d8c9ee4f98e0872a28a04b30273c386a555b1ce8a72fb4ea305333909a8d7840836098dcf36e3a4a5b230dbc22fb97ad24d186b8bbdabf3b3d17c4c1a42931a71bd92d84faadf9ded9df816f8620676c4aa050209c1bd7d32377108e8c8f2bb1c1dadc24cc1b14e69f3ec92fa5abbaa18593de91f8d577590e044538ec232ef5cf362849f6994279d88da7cab6eb07f89ef270300fdf028e38f138c4e62dad2612fa658c565907574d3ec2d8faf3581932109e8e59570959)) A) A A) (q (q (E 0x135c27aea187727942af8d8ba5473979bf1e) (q (E 0xf1964ea0446be02534abbf0310a5c0a4f6d2a893d9) A (u A (u (T 0x206a7e7c9d69cf2e95d0a0fffa0fe739a3045c579aab8a79bf9bb7582b0faac7e0bdeeeb64691135b12723fb047586e6982d72f7eccbad67a2756673dbbd98c62d42698526c3c7f726fd7e689d20404fd233d565b085f9fb3ebf8e6979d6e5807120498ceefa9a29006ad0ddf271a3ab389b9ca7ac960cf42411e6ba9dbaed236af2e12cce35fdb1c47e3e7b7b759c36d2abe4d85fb1c2299c29141e160b246878a782500b9148) (J 0x1541decd6ea543affa3b2c209c162a556cb2f413ec99f17d78fb362a64dc234072c22c9ea86f7ee0dcb8c22680b549c62bfb7a421783923d06dfa5e108caaa64c851e70024aba2405abffa519a3b4c7540e403d9970f9fa3094b4be26e9b89672b0357462644799cdc752f01f047f2a1a19fc3d387696a4a032bd5303442871f15138f3a45af7bf5a8062f9c566))) (G 0x16ef02ae2d61fb8f314389226458a8b5945a2328d9c50f8e759fd52131a6a7dfb70b775a99a0c8c072f0499f912f09218d436c335fe60dbb58c217383109726d37e06754e1d68cc6731fb935385722b22a1e3a8da7390e732e5ec93a3443c410829ce2e940cc26d8702e97d678ba716527e327f075d18bb549cc391182942f62164dcefa)) A A) A T85 (E 0x1b012db451ea7b4dadbe2ed3ac0ecf11e3e533051e795c702ccd66f3e5222617b519d0204962cfe07f2f77bf0365f88d91dd4bfc4bd8d974237baeda29ffaab1b39b6a7a99eb24f8c16c909aa717315294b09710a43cbc81ff924fe2749b32856f29815fb4135f0cb974ed3d3e1098d2ce6ed)) T88)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T90 : B 73 15558448929359857808854244845915997435114930 :=
  (q (U 0xaa4ab3917ad174cc3e91472720aee84ebd6cb37fcf7a4352e4c6aa4b9018abbf5b88f1b9efc765c4) (U 0x437fd4b2224290ef0a493eaf198ac52d4) (T 0x4b9673b829f0cd3af5a3c54c2) (u (V 0x38593019ddb8d0a8d5dce23a646df3813e312b7f78c511) (q (q (q (S 0x27fd7) (V 0x5b74a2d9516547dd51c196c46fe1f6) S (q S S (q (W 0xba30163485093a62a27a950efa2cb7f21d47c8c90da2d4f46c6b016107e2353041c48c0a0de641eb2ca35b1f097d50e7fe3f05db51e8eec1e3b8197c7ad4b2bdb413) (T 0x1370d0) (V 0x386c94f1151ba1101fa688d4272ecd318632b2) (U 0x29f09b23b)) S)) (S 1498) (V 0x17c049f884fa45df33c94ee070b3e871117f) (S 1498)) (q (V 0x8d908850b2ec81a1b7800a8a58622398afd63c60433e94736021c0571deba51f36b8bd0d64adc116a3f3da680ad060f8082febefb558) (U 0x7051575df65233867fecece9f2b3145) (T 0x207e1f6445) (U 0x35e3726297f94acbfce91c04d)) (U 0x16f74f985063) (V 0x44667459eb9ef9c664fbed988ee0e73ea077db3c6668fa9406ae8ae559b4a55812e7053df636c))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T91 : B 62 3709423286762203647817193232993125304 :=
  (u (u (u (q (V 0xad4db52abbf51df25a0ff35e7d87503c6cd827ec4634bbee3308c7ea836511f21ef7cbd066a01ec5afc2849246cbaed7ee9c602644cd639b) O (q (T 0x9d070e62fd360101) O O (q (P 12873) (q (P 1785) (u (P 0x624ff) (q P P P (u (u R T90) P))) P P) (S 0x1270041dccc9e568424) (T 0x41a4b7d9d37e32471ec43903db47b5a89a1b86bfa9b386f92f44ab))) (R 0x9959a)) O) (u (T 0x3618b79fff3505e078c959336420ae8cacb98e2db1a636e2d91aa3724) (q (T 0xb2e0876a5f92227b) O (T 0xc35b7ee2709e89b5cd18d2a82c9aee6aff6fee91f61a4770a70b53ca120abb99d52e) (q O (q (U 0x74b3f562ba44f8ae77ae0fd5dbdff573ea4fa3e0a7fbcc79be2decbd77a2b507836cf41918894850f62753d6f6f847451cb3a39bc452) (U 0x3075b1d68038f4b1a870fcbe7c6840cb37530acc6ca4f940d2f1c1aaf4fa090db0543a233449e79012e8) (O 3752) (U 0x2dc68b3d82ef19119d6a93c1ede411ccc0f8b32f535b7050b009aee6d901611842f84d3af1bfc9833837b)) O O)))) (S 0x5872ef9274ef545488))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T92 : B 57 3622483678478714499821477766594848 :=
  (q (M 2251) (u (q (u N (u (N 2388) (u (N 2344) (u (u (O 9426) (q (O 3800) (O 1822) (q O O (q (O 3752) (P 91321) (O 1341) (q P P (u (q (P 0x34047) P P (u (U 0x726d126e652ee66d5b254) (u R (q (U 0x9d1f7d1c3b16057a73a3891dbd8fea2f5591181260a308a) (u (V 0xdaf76c75d9421957e5560f2d4714592bd15526f6a8a1dda8688339ab81daef61b6a5f2888e6f15162df8c252e7ad2caff30614fc76b74ce5eff330e76a3de) (U 0x219548c4122967a0b2d252929b09dfa0b756b363339b)) (R 0x2be8f) (U 0x775aee33e37ff8be5747f06f4a889437bd1fd08e54b515fdbe515a7ec9243))))) (T 0x3ec6dbeda3e081c51dd74e33545102c3f14da847310fa92a3338772a5e0655f655a)) (P 1785))) O) (T 0x1113a7f60a392c46663eea1ea59f909ab317df9684a50ef9bf5449))) (P 0x35419646))))) (M 1892) M (M 1892)) M) M (u M (q (M 1892) (u (u (u (N 4008) (u (u (O 3834) (q (O 1822) O (q O O O (q (O 1341) (q P P (u (q P P P (u (u R (q (U 0x13c6b50f32f155e01c03105251cddca88158ce2870c207e323c28d1f9ed8fb1423a) (U 0xea5e37344a670dea6ad4cd3277fc235b6b3eb6e2c388b2ffcd494b63e18ea44d1cea89974f64eb54c2) (R 1611) (U 0x16f5c696647f14260))) P)) (P 2118)) (P 1785)) O O)) (O 1822))) (u O (q (P 0x1080e4e0) (T 0x470bf9fc4ddd9ca493165031abbc15641e537) O (q O O (q (O 1341) (q (S 0x2158ab87c5d021e) P (u (R 0xa111144) (q (U 0x120b3c98cc80fa2eeeb4161cbce8bb40ebd56c2e87e45c21bb1a1f2877e0527ea87cd1f986648ed2c9375a61b17b2) P P (V 0x3aad612c2698f86466965a6ad95fbb26e9b8d1a332a1bd021bd6fd2a8f))) (P 1785)) (O 1341) (P 4668)) O))))) (O 0x12717b)) N) M (u N (u T91 (O 0x23e18f))))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T93 : B 47 3454669645765985965558507696 :=
  (q (K 0x28324a2) (J 1491) (q (u (u (u (q L L (u (M 0x158a33ce) (q (L 5152) (L 1408) (u (M 12474) (u M (q M (u M (q (u N (u (N 2388) (u (u (u O (q O (q O O (q (O 1341) (q (u (U 0x2da4757c11d426d09e199a5ca69d2f0723f809935f1c644d5c3ac368feb1ab9bccc4c881f756b26496a7e229908576ae9e662410c504e3d773cfb7435c8eb14d1591f380bca1ee) (T 0x1110a4070fce0331edbf7d7ad6feec2687ac093ec45dc31bb)) (P 1785) P (P 1785)) (O 1341) (O 3752)) O) O O)) N) (N 2344)))) (P 0x80e4ae658) M (T 0x18187c5f99761260776bc978358f35d26c17c3bb3abf2d4255fe8ba8eb6a417))) M M))) (N 0x3a642e0a0c3bb))) L) K) (P 0x26c02cb810c56ed427398045eef783119613c317d0d8)) (L 17928)) (P 0x3c756d0335ae40cc3e119f5c1f59107ec391ce63ff0e6e35171) (L 0x56475) (u K (u (u (q L (u (q (L 1408) (L 1408) (u (u T92 (S 0x90a5ee9802f987cddb0fe435cd416b)) (R 0x273db2c3029fe7147f0bf3f7)) (L 1408)) (L 2161)) L L) (O 0x4e5adf0362cc)) K))) (q K (u (u K (u (q (u (L 2161) (q L L L (u (u M (q (u M (q (u (u (N 12542) (u (N 2344) (u (u (O 0x7b72f) (q (U 0x4aebcd6473842f3d608bb3cd452ba) (P 74149) (V 0x104af0e3fd937f12942028981bddc72fe6cca4f0eb1d41442b6e7ea4889330f6e404e7c25cb161d11c58c6ac681f5b125fc3d36bf8f606a373e1b1fa4e6db80070fd573e08fcdaff33520b637c) (S 0x9ea2ea172e3713da449046d5612cf1fb))) (S 0xcff424289fead97e7)))) N) M (S 0x99746e08b16b02d4d2c1b023b289fcb1767df34f4a48515) (M 1892))) (M 2251) M (M 2251))) L))) L L (L 2638)) (M 0x32c91cc052))) K) (K 1431) (M 0xf0830fbd8fa263)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T94 : B 4 44 :=
  (q (K 0x2a4ec2a80f6783ce3f89c1f18f81e60ed6c80a659588f84e6c5e5464eaf037c47749d24b68dfc86b69dfa5079234e593b968bee8c970a65d1bb687302464a49c88534dbed483f2afaaf266175741cacca3b393ea6fbbd986d85d62ff63d115060fff101ea1f5154aa172ecfbc0fd83574185f0be2b412af43f56bbbfd5b952f0c0b1e59507cf333343f) A (q A A (q A (u (G 0x84a933c9a0a5da4f86c9c2d664b9be0fc6dbea433792e81369aa9d5680f) (u A (q (u A (q (C 0x1dabb13) A (A 3161) (u (q (q (q (G 0x255a3ef114f20d1d82cdad176521cb76993f7db756af) C (D 0x5ba7c2) (u (u (q C C (u (u (u D (q D (u (D 4061) (q E (E 1828) (E 1828) (q (q (E 1458) E (E 1458) (u (u (u (G 0xb4b0199) (q (F 2304) F F (u (u (M 0x191dab9846e4a303c313210619a96fad935b73134f6507977e) (u (G 1941) (q (G 932) (q (u H (u (u (u (J 0x5969df) (u I (u I (u (u (R 0x4260b2a8f941b33f4096e850a1cc70d4f6ad8802a6ca7e8bc2f510eb684c54c90873164) (q (M 0x7845a43ba19b) (U 0x23e246c783d69e10dd29a86fc63f11820bef99913f5c5d14f7b4d99e34a17c04f544fe97f5ff63461f0f104351497d88bc97c42e94e3e7baff68543211b05791db26c8464017) (J 4869) (q (u T93 J) J (S 0xc5fe9db4e5e943e1e51b9e1f23a02bbd781aed5046455d6f89931413a833fa4716fa67688c8fc749693dfb75b01ff587637b3c91153a5f83a4e8182b81d0fc3183437f113aa047e3222b1eb) (J 20470)))) I)))) H) (H 2425))) (G 1497) G (G 1497)) G (G 932)))) (G 98539)))) F) (O 0x7cb570fe0f2ce17d0ca43bc7b4ba110cb34f8bb64513e29290679116622290546bcae109ccd18a40d45ebab95a9e2dde1132378389ad77d7ce0c4a02bbd6df5aa1d5055b05a07c0b424e0c9762755639))) (E 2009) (E 2009) (E 2009)))) D D)) D) (D 10699)) C) C) C)) (C 2293) C (C 2293)) (M 0x86f870ce42594adb41d198a7b73e61adcb65e8e88aea89075bc7e55ed1d38242d9fe327badf5ac82bd28e370082a4ef931ac821b8d52309dc3ad738cc9c315fb9dd0c6334e8663ab9c6b2c4ee9b14abd0e10ca49881269ac29eac255cbfea299) (C 0x4a631d) (E 0x36c927a1)) C))) (C 0x74076) A (A 2654)))) A A) A) A)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T95 : B 11 739850 :=
  (q (u (q (q (H 0x181f488fc6702cedadef14c911d96de10fe7dac9afe374d961e5bff79df86d82c5264869ce7eb40f7cd1c2d3952786661) (K 0x7fd98c51aa36b0e662490a692dcdb3c117b013217a8ef87319579318aedb65e18297cf2f90809b4eeb3526e2a7102fa1839d7f9982041a4744bee01837fb54ea2fed6b41b8631da6d789bc96e5294440061a794c9e0250aa4f2e7b04378e6cb920bce2467bb93114596cab0fd8068413045622e978587e7ec077dced4503d14bc4bf78d9be385d987782c744c4a90d443c937301fd400d979ea5cd0f3fc5ef008ef34a528b9d8c255c4aec49f0454303d1b912054d04ff5119c1497a8d77684714f80d3caa898b9ed7d63a8c96f1f14dff797a5208c196a22196e40a) (G 0x307d58e7ab18b8bb47986c7d3a8474ebf13c4c4aa85e0) (K 0x6f37e2576bd0a997d94ecfa3cce1275154753e3914e12b39a564cb34cbb3bf5258a4503939381f495d088cfef6d5c97a32f9a65bf9459420abd0e495ba68b7b8d215e004b8b223df0ab27ea25d886df91aecf277e6a634401e38fb7b75fe68b6bcd53b5af)) (D 0xec1a9e6f572) (I 0xe6426276d8778816d393ba7179cbd9ffeabe274cad9575a0e32967b436eeb8d9ae70e6a0a622b30982d3b8dce1a8582c3575eed64ff33cae1a7246a516afdcdbc6b4630c5e555c3b20a771edc81a3c3a1c128471dc583051224e645e55bd06f6f6eea049009d52d060a2b4afb0dae8684559d471a9a3416f99c4d4ec5763859960ddd1ee818c26d76a3ed7cc03fe747c7d1bea036693cf6452e4a53887098682b9232a12c66fffd48c9a8d0de8b80440dbe3e2dd50aac768545586e902849dfb4813dc9fc6abd036742a4a956bbb083b909be642ed1d381d3) (E 0x3e9a49624666854)) C) A (J 0xda4bbe18db33bcf3d973a1d2416bb5244174c5aa23300b3efda49f541145196310c9fb138594238f3fc4272602b866b1445e80c3a1ce1c774a001b650ffd05969e0355a1fd7ea843f408d0a9f931d876dd78505a9c71db0ed786d55a11624fdc916ee31537ac22e5f53ae61d5b6647d45ae53767cd2bf68725c4a555ab8eaad89422f6b8cf76da870adaa747d1f94d92bb90c4940e33c344a7f6bf6934ce18adc22af1be145c1df1280ae0e60bc5e21a52785c28de8469cfc71b73902c94e9535e08f749b68395e932bb2a82586a90bc62490faf5c512ca49b961a3b480008749c432a4a04910fb880e176b04fe06bc8ff8df64f2ef9d9da4bff3725d8e3d369c8ec055ec33dfeb58776e0e41a8f2c147e690e84d7242db1ba8a) (u (q (q (C 14376) C (q (D 0xde2174e) C (E 0x3fae503c) (u (u (I 0x30a2e975f536449946915f18280683e3ecd0216c80c9889ebaf8bc24d91b4b7a03ff9e3a188dd624055263e3bca23573c6abc9d20f9f54fe9161a34da6bc9cb48de6f05b0d39b64d91c63545e4216fe8b84e56a18b0) (q C C (u (u (u (q D (u (N 0xc7e2ebd0d3eee246515c997687d6f8a3b9ffb30cf4e0d659fac21301f0e1bf6162ba9c333a63fbf466fe231052bb5119ac6566046f784e94f763591ec1294c733ed416f21cb0ab52648eec188940dc34c4744e067e3793d2aea3c55b37f8b2cd3ba65fa6986dfe80352a7db893f577e9ee77487c54476eef9128403b724e08e0bef0154fc5d9a7dc3adf7e74352f0b8b1e955a60366c27e2a383) (L 0x1d59bdc0bad126839c630d22f3534bf015f55e8a279a75c0d988b26138c0d27d7f86a05cbc24693)) D D) (N 0x8ecfb8e3a94aa7d4ed95287c88d60ad502a27a6c66ca85a36d36f30b8e5e2eae44598ee54fa43a62d35f1a296f844c4edfb6e033dec0e5218e6f8283d0424d4f8ce4f1e47cc777746bf1ea8e1feca90c683a763b4df5c8b06b16a1da61b3047d6548639f7ddbada69d47c1)) D) (F 0x103496e0a53fa04d0797ed7a25f24a6)) C)) C)) (C 2293)) (F 0x1c5e04412e514fe3d7eee68b3593) (C 2446) (C 2446)) C))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T96 : B 5 180 :=
  (q (H 0x4bf41a78e3fe68ba82c14bcee866097fa2aa74478afb04eda59e84be829bc6767cd8acf61d950af55867f34c5603ea8ac8ddb74c81a1932e4e0227c4bbf5d97d46a4e82a0bb4f8295c049ba225e07bc5a9ad264135095c24ba2cda31f499faad2c211e4f11a86cde85997ce531a248a09d55752a2cb4aab33f5a7b610d0ed61e67353607dd0c77520ca85c9acf969041ce5d0386bb17e8e4589e1dc6a96d2217e9aec77e00b94539ecddb2cccbd4679261a627b0671662ff8acd3061b10b4261d3721a8a76b4582403d9d6f656d2b27ea8f42bd1c0249e4e263ca8b97f5c5a9e0389aa69302a3ef13b718bff53cd88186c937eabae950382ef2b0961d103e41d) (C 0xa1f496ac38a80cd) (q (G 0x228fd2be7e3face00ad9c96e0b28a7ac093fe88efbd7c48fef23a00bc79c3959e3d9baa4d8639170aa37ca21ddf8dcfd6b5759e1dec6312aaac0686698934f43bb7922ab23ed3127654c5dddb) A (u (u (q (u (q (G 0xdb0b801435c309184f6614138e72291c5b4abee51e5c929fc28ae4c1b0543d8e890e9d4311119de60aa1b738ea0107cfed988ad37db4328252114a3d14cc1d67ad245b14c541c19c4fec1811eb15b3425fa4ce026f08181e26be08308118f301d65c1ce00157984cc126b5ed12a9bcc45c2ae2a3e3122f439126fdb4df87cf62e4) A (u C (q (q (L 0x2130517346105fa00a0a2ebdcce4f7936615493e29ee1fbd7a615c9902ea3817dff9ddff2adc1588dfed90b49d5a7ee018e592946380fd8ef2d6633f10ca32ae7f6525dcde54829354050721ed5679a31101ab2a1f87528473a27478e21fc66c7a6d71070ce247d493752392e66f9824650489d1fe364f430581981734289719a250e193b74d3a25270cce3264738341e430d767a2058f26bc4208207e75daab9b7805eeef8e75052def5d2b907b7f76394642b8f213090b72858ddd6ab7b00c40ec89f0976aaceb592b181c87e7cff22599b26b130189de1bf8d1cee362a698474a39c2fa3c0a5a0a35e2009f84853b5571b8128ffe24f16cbbafc48cab644b98833) (H 0x554a1a4384a7554fe58510b1dc0c56e4c0e567) (E 0x2d56176e8c2f268645a89e49f17688c7578e142) (H 0x75f60eabbd80c09e042bcca7dcdf8013312620d60a7a797dd2b0bb03a6a526919e36b69df27852a115f94c163e0c58e1b7cd)) (D 0x7a001f2506446edc52a0) (G 0x420df2f015ef8ebd05bbf129801802b03cf345ff356c648b091561b6441da07b7553aa09bd99def0e250f3009c12dc2a75dc0bd1db5c9a6c6ead95c61594b5623114d4301e694424d66a74bd1b753) (G 0xfed8ed7b9c6d08d70ada44f19fed418489931fb08095c743))) (C 0x6dc01f9a8)) A) A (u A T95) (G 0x19d7dc43997e87a)) A) (u (H 0x517e0ba872c1ac9470a2577620e236d8a08f9f2c52e1e0856921d01a94c2a7bc9d0817776579f067046b4e4f32b7ac3f71fc163dd0bf863b22374460e1f03477bd9c5d1235a351169876d175539c17385c0575a94a10d87542f3ad0b2b2495f8076f07a11ce847eeb5007e1f05ee697de78a39929d845c4ff05c78a3adbd565bf21ad35ca9d4cfa834ad9bcf386cc3713553dedb6373893c220e42583e42a82a15f823fe8bdf27a764a) (q (I 0x9e1d2dc5c9945054b21f29653e5a3f95866563bfb030c40d2b33e761b19e015c827412d052ed0a97c805968995874e127b9f71e8c7e4bda9b50c9c1ba4b767ac229ae0189a49a7ea7486343e55b27c6344218fa944e383da5837fc0c9971ed9195107d18217e660272dd143a69069effb48658971a14e42886745b3e9184b622b43b59c5a4c18e4eb28fa0cf8ee9db14acbbc0abe3fb8c445dc1fab5a8222ebd49d10f226adf14576b69b8f6493a95f4865e5a0f9518b815cff04d83facd1c7dbb895d89f35c8c9cd6dc82b4b44bbd8e84daf2c96e3feb9646b69f7e5ebc3fabab4e750ff2683f7c7b429dc7eee0471bbed69cc9c1ff12462d2ae7fef6ee95fb1700917ba5b7590cf26b080f040632399eaaae8f4d60f2bca5ba18acf0b874e85) A (F 0x56ae3eb453d83fd897829fb4d73a54bede82a54f8439a87e5b4ef143f345095bf6f650f929d33477179b8605de23ed1d871e088879d9f0b458) (F 0xf0c7945cc3710a4fa51054f)))) (E 0x2af6eb2c1a729d52454f809cf3670a1eefdafe9e87a571c191)) (D 0x64548a686c50683942dc26b3271081854ef847e653a808d6d73ac03a40))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T97 : B 21 777556914306 :=
  (u (q D (u (L 0x18820df23cd550dbf7d418d3902817906b6d44ad903bc7021af6222af0a885b0367992761e39678c1542486686d18e3a3690684acef414829f869affd5c5ba20bc7bbb893824de72f3d4781c75fa105) (q (E 3976) (E 1828) (q (N 0x54a1970d0826c748f67f33280e80907c735c4c92d2bd9b653f455974a78df089089138850eb95c5e0334c1e63a3e4a06a76e0995c5e9530a4b7aabfe889fca4ab64266d9519a1fcfc0f877086c7c7dcfb707815cfbaaf875fae74204ca65e68948809380060e41144ca81a1667a5a05136ddd85e4b7ffb28134ae8645cace8813d987882ab2975508480f297ae18c2f3896af0dd921b94cf9c445a2eaa4b9c69a7abb2d271a6cc175243630201d047c05c) (G 0x11597691605) (I 0x135fcf1f9fadd2674d88167671d) (H 0xc235c1b5c7ca746c89101e)) (E 1828))) D D) (q (u (q (H 0x734287fc6c91478359) (E 1828) (q (q (G 0x8cd6127) (u (J 0x57d5d899232822e08192b85991f097aacb129151a6) (u F (u (q F (u (J 0xa96ed9ef4085ddbce325) (u (G 2083) (u (q (I 0x33a0b2) G (q (N 0x11ccd3f6e3083dc6d0f0850bd19a5b3ee77e1eb553c0abb5f64fbed4e4303077e0850451a3086d1cf16fb1f0990c213) G (u H (u (I 0xf232020) (u (H 1798) (u H (u (u (J 0x18e696cc) (u I (u (P 0x45575754769711612092b314a72f1d29300fc5335e409727fef726885a) (q (L 0x286aac1f836795a7f5cb05c3390) J (q (P 0x2c62a2104cbad8c63e9e9d2cf6e76b3da1894a7891b93681b87c5f35f0fcc2d844b9e1540c272619ff04dc) J (K 0xf090e8) (u (q (J 1491) (q (N 0x14f06138f9bc5ea35cc25313d) (K 1431) (S 0x137015d7424e5b6feafceaa328a59ba61843a3302a0a87662ff0dc16fee3d7fc7994f7e89846c556a7030e5be6fa7eee6e7d99dfd5893dc14b8e279e9107f84911517ad917978ad5315011bb060e9101d428fd75d20e2b26d8c09cc2ee80988644f8a1af42d85aacafe31c) (K 0x67f8f)) (J 1491) (J 1491)) J)) (K 0x3b23a441))))) I))))) (K 0x1469c15fa7b40ef)) (G 3976)) (G 932)))) F F) (K 0x4d2f4bd9bcfda9fd81cb923a37ccb017)))) E E) (H 0x188f25bbd27d01cc) (I 0x5af4d425accc34d65469a770c961805d84e14400da3e5519b18ab8b137) (H 0x2c6790d1284105532f390fc3b6af655c9ce52df13669ced616884e6)) (E 0x38fa1)) (G 0xac2f081b7)) D D (M 0x93881c5f896bffdbc1e01350ed70e6ab4c4efae2460fee184e28eb1fdea666eb2adb9069e956f521f6607f6845e93bdee794e2c6f2ebc9437c69b21f982837c39eb5a00059fdd0b6b6e46dd4a35e04191886836c508a4befc66a617c3)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T98 : B 23 12440910629643 :=
  (u (q (q (K 0x594089ba41ac9654467435d717dc85e6420d6afa5fe535db1ae1b3874ad7aa9c1dabb5c62b00f903304ae247b4f9bc05ff729b487b10cddda1419732bfb77ae472aeb5fe475cf55c988a67f95a24faf73f379309e42a2675f95fe91dbd609a59a) (F 0x7755bd) (q E E (u (u (u (K 0x839f4541e6159a6dfa7c63a8d981feb4078349cfa59c818f7c8ab0a888bff2ff0ff768f395e2a0924cf0e05377f49047e6def061558eabf60c7bdf5d1b74739c23255001545982b8248f9836b5) (M 0x5c300e7067cbe23438a57a9f2de6a1fac560497564034c392f8d7a18895e89f5fcbd2956df7b0a9ed9b4f893ce0220b87e6580e422921ef54a2c666fb4069f46d2a93b1c6259c6d1b8e6e9ec8f248952807c7bd81619b6e4c6cd20f22b790616b689c32698956706032bf6cc47b7f5725ff7bcbf6d504e1b9f487631db87719dce21e5f64d8bd4147ecab00498e08db24cfc5bacdc98faaf1867a29743a22d)) F) (M 0x33bd5605c2d0eb1908833650c7219062c76da3cc20e4ab307c20ef06ed73a6e4033a9293533eea70e1efb8154c19026735ea33f7ce44ad1e5bb42346501616b4b6fc1afc5236ad84c935fef890a88fdef0d56f5c7cdd85a9ae6979cf4a84f37e5e34364b2b7372b721559b9c6562cb15540de30b8fed42793dfc44e5c3e88eebaa507ca837a589d5875b3652b141633aa6615e6c2d861)) (E 1458)) (E 0x8b453)) (E 0x16a4c3) (H 0x4c665a8233a34904b9f31205c93f4a1) (G 0xda114f13686034d201ddce30dc)) (q (E 0x38f95) (E 1828) (q (q (u (H 0x5f76a164754d66b04c8fea07f067178867ef) (u F (u (J 0x2c874dc3ae808e28abe7bfb36fc3e68b115d7cd74f9732a0d3) (M 0x1838903752e0fb5926a5809deddbb3115f53158f06d0eb86417d181e9cd9e9ecbfc81e87ce4b8d6b2839bb1a8e91ddaae12c2943ee1992b5753d7f37b8ee575bcd439afa601efdc21ce056301d340694582435eca8341d851c0db58fd3534f708d34c5e7fbd4d712932ca566e7c7c8970c65eeedc0c3cf5bff0036c60dcff85662448087088139537bca4cb6c87e3a3f47666fb64fcb9288057a137911b622b803f75099821eeceedbae8)))) (E 1458) E (H 0x3b7f1a50fd066)) (F 0x7755bd) (J 0x236dcbf2b118841666f4465b3049b270bbd3f691ca67b88ed357276d8a7f44ec81421eb17bc0563d6650b72d28bf311818725c2ad10b74e89519) (E 0x8b453)) (F 0x55322c)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T99 : B 17 3037331696 :=
  (u (q C (u (H 0x6f5b2671acf1424738f12bc4f76053e25a2006bf0cfc4d2f55b7dc5ac1328a93e6b2e01a0ce62be7653d3f8fadb54f1d87ead78e42fb3624cdefb1331361e3beeada9577abfec4ea113500fe16894c26f063c7c661f6dd937b5824ae92802ee223fffddf787ce5732c7c82eae5f753b06ef1834e816340d9ab442a899c598235cc83e9c2bd2fbf3a9d720292f05605e12db70c631b1ad61c93911101) (u (G 0x1de7858a3b6fd421c7e52003e5b1aba349f99bba7164a7364e2e4da00c73e62e4d5ca4c2) (u (L 0x44b2b24dce2cf5b41f8fd88cdf62bf2c2a4e7c0f5b64c7272f6eb1e133f98b102d142012c9182d851d730cefd99d41d9e03e405c045e27fc8a0d6459c0e51f2c3effde33ea9aabb3aafa9e20336e882a0807e29640c9d19c7f3816ff9c8ea033f3bd69ed5cc0a9908a374b6345d3729e764ff7b7442979f610ca772769f19e67aaff584da03cbb7502814ea374356778cc2533ed1341e90f4045ad64d20064b44c5f22b232d449c4717c4eed3ed716b49a28e194a36ae3df64ed908dc95494e4cb538e879ac1398ff3e48d0d939d09a7a28ef73408) (I 0x8adde50352f5a776b1d8099b446edc5b3498a3fdf471940881342741a1242f3303385ddd894b88d4a6869f1698b18a6b2246691a685bb919e8c1e8c176c800e2c6a866e52bd2426ef3627b79068644)))) C C) (q (u (u (I 0x2e0b8ccae6ddf4374bf2b9e045d6d77d40b49cdd916c8148ae600835597420eef841007729f92209446982252c4) T97) (D 5839)) C C (u (u (u (q D (u (I 0x322d55ce93d04cbdc65bcf6ddf3b1891d3ca533b0d2232476fdc67eb8ffcfac30fcfd23a0186da297c517481a1d559fa0f6851a0bcc02d6cdbd6572edca64e0eae29f2689433d64291718faf2bd44d60036475897f2a00764a40a077b57b133d1982a66e347) (q (E 1828) (E 1828) (q (K 0x535674cd6484e4726b9a3f16ef404ffa350917d53fa19563e0023f50b1529b9b6d6ac456ee80cd7c290b9e776ef419a1323989fb7aa3d682ffd91d78d3b4dc49f539cddc2163f8043995d4a5bba70cf58d9e44ad7e21d43b9207998f193aaa4fff7f9221f126bed64eb884aef8606ab0e38244a04ee73835f23931e156ad5ba938e809e6228fd73fbff24dff45ef89acfd6d1d62a38f2ab15b7d2d3e73896786483b6cbe3d62a72555e3d86aa021cb75ff16bc83ad7489971003b) (H 0xbb5334ee37cca0f0a9c60a9a75bb) (G 0x12454a9123eaa0e963fb3df) (H 0x4eb00d4cf0c1bfd25c7)) (G 0x33a7a5d9))) D D) (q (H 0x13944fa8d78cf0ec4b3c887d1db5a700ea74d24bef4ba178783815349531ba2a516d0) D D T98)) D) (u (F 0x107089c60a70ffeabcaae4389) (u (L 0xdd373cf8d069150a684dc0901f3a2b528f006ac7f30f390e2a4a966b573e6b8481296e2b25531118e54945af03c1ea247f99bd9462c57a1c9b33d6c8420541410e4451d74e03d55bf305608a53142f2598e430f2076be0dc2b1f6379b5b12768829a404d23a142e78300b39b2ffd5db1e522a06942242adbc24f3f5627b51bdd92a59cfaf27cab285446cf9154e60b835b08a4afeb5326fbe763b36fd30b6363fc4826c28daf9010c5dc371e4596d6ebb8f173f4317c16f0f4336a4ec77f4a52f0d82e23d3214d49d8cfb3cb50fad4e2b4b91ac4d2215806012707b4f907ea) (H 0xc90f5c3a5693f2ae093918c572823f2af13ac69264204cf04f47ef0a63f98ebb6b966cc1098c63792d540527a8d9192678c991c4cec49365ef53d6470bc48f84072a6a4ceb34bf3b0d632abf95c6ac65a44))))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T100 : B 13 11864576 :=
  (q (E 0xe10a1d9b6ca1bd7a73c03bdc227a7547623f) (q (C 9494) (q (G 0x69a43f8dcea8fe3837fb56503053c9b9dde73851fe3caff3b66a88c6a38b5327c2df70412923a1ae3f293ad0f03cdc8ef2aad04368d826bb006214247163c46dce79b563efcd4c8cc2817312582a1f8e387fcea48d3c7297dcbbb32d4cc312211473950f8447f5cb5ef7a0f7195fcd0908a0c942cd313885a9d819a3ececdd9557fda8c5e8a271039dd4ebf75b02eaa2a5d9d4708dc0aaad704533d65fc047acb3723889692f54ead3b99cd04606f6) C (u C (u (q C (u (u (u (K 0x370cabd0827d7a5ff7e907e7f8dfcb00862dc0164a0c4d718c757f7e1d618064e13f1766144603317b480e4aed0e050dd7799d7c6a2d53e55b41394283d2ad2e28e48b37320b98234143814c05e3dc41f7b936d4a512aa130acce31e3d3884ca290eed12a29e6a31659ea93f6a2c9759ae70447985410e6ee923891dfa7fa88c2dd6264b990346dbe7e2fa4935fc40a1fb59b29c5e819506dc1008437a8dc0c6467ff7c6d3a2e0ad4106e95c38a9b4252a06) (J 0xa466193a048140aa861f3e0700d3dcceb7e46a2099fcabdae595d70b09e716c658796d59afacb85471b8f95810579045ef1472d70fe6d91463f3bbc1349caceba108117f538bcf3c68ed62f7043df5afc821f554122d784f7ac8e44e8ec406715bb546d965e8cb184baec40a5071184fb0225808e35b638bda69a7428eac5868219ab45fa97cdbe2d89fa9c0b0ddffb4b4fa39017bd6e5a24d6e457553512e2cc10cc)) D) (H 0x764ce295caf653d673eae9e416dbf018f9bac6687a2c4b2542c73801011f9b736a730c867d2f0c8bb7d6463a8160671f45b3677c8b2be003d67faa27720951ab48771346871d1fc6444036dc7f5c1bddbac1f35b93ef555221ae38e50958a5b5d27005cc7b6934f324ef526d5cfb1d1112f39e93f18236997bcc3e4129f575abd678001a554528e923053a547398f28937d3c8e85a5)) C C) (H 0x9e3ddb3c3655c573f50964f60f622d22d29438379fa357a6c16eb434e1b97bb770bbf9dceebcb7507b57583ad4ba856930895b03bff6947046814f997344eb9830597cd95ebf217ddda91547ae70e85ad6a4409c62758278e0ef5002012c20b0bb119ef3e4f26f681062bc848f46767a302a82febdfa8b354f3b0ef7717dc967c9d3f85256346d35a6986045cd0810b413264d6204abbad31f52bccecd955b807609d655dc7a6f5dd98ade6dac1e72b98a86213fb03ddb0f3408e1420c8e9d51e69ae7d3da2d0de41dd5e1bdd26967ef7af42c5c2172a394b77988e632665b6c947b62f1f010d698537f74c921ef77390c4502b00a724e5b94b36caa81b89bdc56d6feb2f27ee5d67e262d68022ab42bb46a0de88e))) (F 0xe136aa4bd63fd1dd4b643ce58e)) C C) (D 0xbeca259bb5f84b3) (q (H 0x359ebd1b87868e3ebfbc752a99ab03d4dc182e473221e7082d2fde31fe47cfc570b75f4eb90d56c32c0cc41530c9) (J 0x61a9bcbf4e56ae7b08965bfb6b31b89d08fe15815f60cbf50683c6bf6201d) (E 0x4352b38677) (q (u T99 C) C (u C (u (q C (u (G 0x1bff3041d28d3d11eedc9a23dc895047909e6141a8dd3ddbbd6b3fdf9055c23fcdce6e2067e73dcb1ac) (u (G 0x4347de68f74781dfd227037b42c09f26135c647d6c30240342c12cd7ddca0fad8f7f670a) (u (G 0xbf6421e8f27ae9bf03e78f10ff70f132e12435ad16a44f8b53df9623f556a637a59e8cb) (q (G 0x1452b185ff935cd523dd64684fb9b3438a16) D D (u (K 0x5f1194ed177235ac5e8ace32225c0ee5d8c54aeea7064c7f4f9cd839a66801199b83e63b8e709a92b16e080464ab5699d67dba8b7ca5ea6c03d20698772ff9cc6a44c0b9ff51e6e703a00bdb3d70998f0401d728bc923adb4ea6bbb19af4fee1d400edaa30d1c2b98fb8f01351cddc8c86b3c35d818f28c856916d170343a8a6d5efd76270dddd25aad2fedda1571280c5dc3474e037c200299e064a67cd8be6ea7b884f86498a7a) (K 0x258e40551f9a5f95286240134f6561a299c1f2474363331a45ad5247a2c0e2d9842d06df2e119f766fe22bea961456156f3fb4cac6a27310c6c3db2e08254cf5e94c4523a09e1d9779cfcc8b748fbea3760101e415c5257b58c8dc8b1b14b9ad945d186db1f2cfdcca17fc4984b61d07095e915e0)))))) C C) (H 0x14aa6266b8d1f258ba1549d9598d9c2b86d65835408e4118bcfda113771d6b615bee06a8f5e8ea70943e07c6fa54ed5a0bf5ebb7fbedb1f7ce1544dd09b94482be02a6957dbc63669cde8c3820d77b394a2ec38abf91003c860a09a3efdf94d4a13c215c0aef3e0f7174cce685f7c4adc7a550e5a1fd9da6c036ab6549c423510d389e5841178e1f2516ae959d15991dc8f190111e920301f7c3372c3e9776fc2bbf6fac7e9e8ef52fd7d622fac9109c1b61b1bfd0d456962bd4e9fc5adfed3d9e74dcf0f1c22bbed2750509f16b692af1d93adac261e432c3d82ae3c1af0fc))) (I 0x1108ea1a087239a7e3d08021dd0f86480fa652f38e55a11ba77c57b5a7b01e58c60814bedf6c5e31a6f68b22b28c86ae9128493de77a5ca541af71ec210c19ac7318b470ec1bc91d2bd7517daadbfb8bb5a9dc860ddad3ef6c83a07a060593cf41e1))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T101 : B 13 11864586 :=
  (q (D 0x5c6cf2c6cac1569) (q (D 0xca526) (q (G 0x91266886d4e0c4738e41ae7715d3fbead4b68f61cda1cc7d8e490e629ddac68a4a4bbd34848d485198b07ebe5344a2e592e6386e97b475b34b106fe7dda5e4249fe89cd16e0b016c631200faf0022f61346b8261e1b4e7c396d6d50cab1ab921e941e6c50594e8bec3bb7e3a6a59d7b8ec463aa25261a428592fde0b854669ffe039fffbd631c58fcc2f8459d9e79b536f1e2dbf9f27051ae174d06b9765d665331bd42836e11c4fc9b40f0028cd46b55bd7579ccd148e8f809bbb407a8615ef42fedba421ae8fbec821b1dd0348157a) C (u C (u (H 0x32e3df8d37599e27bf7036bad55efff59a300f1048de6113547d636d038ada947c03d0b54c4f99ecc244431f74c04b228243592c40dde2727e7c11d93448a84541a763474f14839a7a2f35b0300fa4796424c00eaa4311362ba2afd910e2ebbdf9bd4f1459f2973dcec074f7d78ad1e2f15cd947dec7c7e71662126da0199b92102b67583b2018e6b94549e6a0d11d38f18a22e642b5ded142d7e62552a71) (q (H 0xcd050e34eec5546dc634e6e9dd94ea84696d8e3588252203e3805da0c69a61eea1df4ed5e6360eb6cf01aa40c2288a) C C (u (K 0x285d13d077d2b605105c67ff2bb3b8a6c80174b882eac4377e24b2eeb6e05c104e010f744ea36439175c8bc1dd7594dce59aef16c8e76dc4a4a5488732989968901d48a479f1cd797984d6a7800a4786cd1a7fb481366712839caa0c1d14158490e7a356f096dfb30c2c4b3736c1e2d4cfe09100f4b6948308321cb14e7c5f111fe6a06d83e1e21d6f26a772bd13d270ff1cd7e05e5b53bca77eb56c8de09484192c95f2aec62e5e173b926eca76759755b7ad96f73d3f5ecc44558812021d9a7d272766937348349026) (u (F 0xd940093500abbb75fb1655bd) (u (q D (u (H 0x72f9ce4a47ae7a4e0a3e6936013f782b9e61bf7b936ccbe59e915a3c15304f7461033b78086d9563e42dcc656df82f19e70f4cb10c1da54660) (M 0x738b4cf0a51bdf96d2faf952abcc992e007f5ffbd0274b72641a95dfcada07a324b9440f3a51a7aa3377578ae6ad09e648d3051c79b9368838416d6e2b951f211ed02da3521a97b3d611869c5172a0e226d1e89d86db4c89745403735f5bf9b71d571010dce442eb151c10bc2cdb92dbb52d6741fe15ecebb22a2ef733681eb47923501e5a21573d862fbbc69b5d3b63f84b14ac88ed642f00c070894f7dc720f74f2321353f96c67abdcd9502aada2a225c1be2f256b9aa6738)) D D) (J 0x1ce0586ec8c6af0f11c185e3398d14cc04f0988cffd5af63356335716fba7c0789564e5a7b927ff8db2e5e21a4d9a3bbd39bd458edc0f5d418f25919ced73fbcac7b3d0d2381be4c49fcb4baf622924ba5709874c0fb83c9))))))) (C 0x29d2f4)) C C) (C 8122) (G 0x1589d1d6de646cebd9228e5dd34a8b8bd58f07c73e998fee499688ee932a88074e7fe40411a6ca12658bbcc9639d2b77590cf9bdbcc51e44dba0a33df1e01e8c81574c4f9d842f03ff7c7b88ccdb69a93c6cc47739c5f44a21dc155d49a034e4411253476a2d459938e8b320efbda5d9650c4ab171df1d2e2337948937944210b488b2d86081520a2d5c1a03e7124c98dec7775ed8138eaa9d7bbabcf813a26e11935f2697c648de390f75c76a176aebd05bd8abd8addc2b70df23e70a6386))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T102 : B 15 190447621 :=
  (q (u (u (q C (u (G 0x57f8d68d353156a0160fa9a86171b67262ad7169aaec20ff5f842b4c8046d4e6b18a5a8bb350c7def9e81653102eb11f125b1246925b919b355ee2ed38e3aaaf1eba935182932177a00da50570934350f4261327aee21780bcf0ff6fed911134f61ce1eb9cefc872998e0aba9c11964eb42c0da6d72f732ac36f37081504c16bf1a13cd8bd858c3e72ded52b336377ee254f94454b84d0ba9cae19ecb07d27d3) (G 0x2bcfe8c4f16a98b4a3afc951a8a9c5f369337cb8d078cddedc368801466d0bf3d3a8359b3bd72b37abd6edc60aa0bb11a2954691232ef3943212fca83c93e5d41075a6f6fc9ff7132eb7291bff9e62ccbe11cbd8d697b269f0fa9204520e43a58a66c822165263b70dfab112d3baf262bd6c99750a99d21517d4d2c379f7)) C C) (G 0x1d7a724a0a44784670e6a85a50373732d6e05c76ee6ce31187dfcd8e6cc9b21fe245f6ff7a5fe3e5b41f6ea396bc4325431e6fc218fbeea09e3344385936d25cda166cf2cc2e7dfeacf45a8313700e05b653db046ac9b3bbda7a96e00a39952f0c2a1d573da98488fbbf45f4c9302078b22640873265bf59464592391b739ebceb4ded1a411843c02b0b4cc3ef08d5e4a35e3c8af7ddcd224efa8a3693e49471eef3086f6109ea66c67998674857f6cd0301f8eb33663a94bcf052e7b05667741f94cb0abf87eb0e44e443c7f612fc1ec04e37e7831aef0d59ce0a1a88356690cb2b3f516f7682138be40a3cfcebb5e0f380cf6a6)) C) C (u C (u (q C (u (G 0x26a09f0a85bf2b7381dee09377ab339193053187084be2072a84ed1c25d8ed79f44458b2b14f78954c397e84f3970a7aef31c8d23964a43c954c66db3cf345a8c92de678a598726baabf53339be5885f125b695e7766d59bdaff0d22204c4d6d1e65e87cfb68ed10af9aebc9c1dd5970686ad5a3b9dbc95b401404c2edf46dbae294b4970392db92c62f21990d5dd9f57f71e48a4dcb6fb3aa8a8d30b4e806e4a91b26aefc13b4ef35897467229d559bf29d9beb8657bb9a6ee2e0) (G 0xeec73cda2e87e1789b72a26ec24d28369103c949608cc636598e9ae698f3ce9afa47fb3be82bd4bd52d7d43d3de40e74c3b75b94aa6d32a7a7eea81494d5888364a06ee53d0d4e29414b844e62351fd8ddb60577927435fa9cc9d77ca6cc2072a37806270cb8b09880f56488d9a1692fa2c528174d03dc5f25b942975f3da3770c032b24d7009bcd49598864c0dca1e868962ab80ac36797846e052eee6ae0139f1b351ac4ea6361711f3d925addd15087ba29630785df155cf910672dd5d42989305ee05eb04a3995edb86fbdc6db87dd5aa4c106bf7fc683a73d951f617912f21ab5ae449e5894)) C C) (q (C 14543) C C (u (H 0x1ae66fa9ee52e3d1a4b7e07367999001ca6f50f23d42a2ff72515994618f0bdf09e1db234142474887f2393364030a827dd66d212aad762d0697d34dd6b12e57ca6c7506da62581f352bbadb779d920ec5c695c83d9bddc196a3b40aa44ab41d8e18ce723a74a762ed1e1a4576e8c837408702ca7ba5d991ee982679b25013c982f0e553bfb745f795f22b79b5858d1269d1abe7ca86139956cbcff669f818b333deb2cf4d453fa8ced742f274eb680fd6cc6add6342d43f5624924be9d921) (H 0xc02712b434b6b307e05122bdbfa1796016391787fdfc8c5d1d816e17edda6a47a72c8b7e9972bd4192fe8584a0a14cdf0d3d7b14547298c6b2fbf3d7d7f564d2264ebbbd40e2d902907541277b2ab1453804fb0af9fa3344600549711062600aa1ce1fecf88aceb47bcfa2c8557596fa1b33804d703fca4a636d4389d29244a41c51a72c9fc766c93a04052afdb1770c83c37921977d7631988f44866e55f188e5949835403941cd0f74e65eb45b5753173428f4b05f2031be06effc249dee59a32fb5c5e7389c4e70ffc2d8dcf98a6e357ae19b60a476fddc9df6b8a1c2c6b4b7c6083f04377b0))))) (C 2310))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T103 : B 15 190447631 :=
  (q (u (u (q C (u (u (u (H 0x81ecd840d8bb46b7e4ac58002b8ead00fa31aced054e6c21843816c5b9ba45918e5b4ca33d1504c2667760d07f9c8cc43a09d313239627e969d6d08d0396beb8072db86b4a7a1b74da52d70e56cf8697e5a153ef583b6553b456d73011ea6c7082f8fb4cf44385cf5bc312be373459b5192e1e9661dd1b7efc6a259b8581546fdc9b7baeac5cd883eb6aa49cddff57ceb82bfc2dbb02a6f60f78c7d24ca82b809909) (H 0x17a0f91e6e27276b74bde208801b9e55760c2f7b63d10a30208ab0d471ee2fd62fe8e55cec8cef2bc06fe0b1c7c1f979a3081681d2ec1caba49ef9821fda9547a69ac5aad2c3bb9ebc189815d7b96fe035517388a05ae91ce32ff722223c552ebbcaa32c8ddc0f109383cfbcb8e32abd4af819a9a89d1fc30056fd005f5e8744176b2daf8ccc49cec7dd3c2e141c6215aae7ef838bc)) D) (H 0x23b5ed021d943cd87033e3b7359b1d6deb40d12293b7a2657a4533835327ddfbeb4b0666a512f4533ef982dfb11197793972a7013415be2657ac156ecd075548d7bc56094837dcbdc6f1f65ecf9372a1135a7180389a3d7a97ea70487c82ef56e9c03331f4198236a15d4c9b33525d83e9267261a5113eb7dad809081e1c8c458fed5a92c59415f73f5e0e0743157f25256cf8533ede31dd0801080156a59ce63465e86aa70571952b216a60c116595a556a4d1f2e0a11da5e85a478d0fabf604be65d9d239be0c470a)) C C) (q (D 0x127cca16bc) C C (u (u (u (H 0x71c80d4cf574c8f91ecaa4ec39e9bacc91c466382aa91013834da30d5c01ebf33ca363254ae3cec6b6b68ec0cfea35137e24f778922dd5a7f0399ada8e899e632c3828f7fdf4078dff4fbf008de5421516123c0b6e66896b07caf6c7a31ce62a38df6ace68b358db8a75b846aa613aeb8c4be56284866e59731a02ffcea4d151c0f0f5a03ad1ec0c0f0f6e8b90a9d380087056d84b887939649b35f56ad894a7b59904e08e) (H 0x3eb7d16256e6a642ff0ac3da188d8953421557db8fa74acecc2b51b7747bb60c4aaf73441d9c4cf04d7571d9a8277dd2d8f31f231a711e8fb36263f9afaac047de5052d6fd755b04ed39d04032afb7916374a7c5050fa08f5cd160b9a78a85f698db32b1e900d2c2de8f48b92cc4e27081cf6241c43d2557ddd60e94a7f29cc550bfa896b639d9dfcf64225dee9f547ab285a418ddae6fb03411ec)) D) (H 0x22e09dc47e2f5bac435ed1e545ad17a65c8bb0b4d5b6881fbbcd40f0bea4d4f04ae1ddb240990e781b971b8475e0437abe323b6f3ee3af894af701e627ad90c34165e9381ac0e6b11d03908cbda0ddfe9bb721d18416d5a7f3e088d8d1748c3ec56077feff950c033e7875f71658d1569527a8c74f23d3e3c82c9f486f06720cf01a573d74bbffc96bf96d6ecb07b6edeb8b1f95dbec1875649e2d72bbe4f870630d9e6ec7c4c823c41de75dc918effa4987c18669a7c4aaf301d3981cfae5cb6bc6fc37d85f8d86e7cbf61f98949)))) C) C (u C (u (q C (u (H 0x554ed78d87e21d7429c49047a7b2c8d51649a89982cfc9944959ede0bd0c2cb8f2ca9932f8f78e78036e70815b2f72aa73e092643e7fcf6637b480f44af53d55ca2c7cd1f1cf6d0118cb67f414d688dc68f2fc8edbcffe7675e4047e5a3a684153bd3fa6a6fb40cb16c526129228aee6695441e404ee938031266c554d936964039ae5f8b67a90f9f0991130402343b508e66c9a7244ed6949d8fcb118d933eebef521de01459e017f10342eb327ccaca26a3aca01b6be696643e59fb277c9238107e014822a4dfa1d970a2ead5e3e598178fa2d08d0a428b143d0fefdb99c2882910b2d7a64d93a8c08f) (H 0x22c3fc7ada75ffac612fb4e788fc68db750ce9f92a6262a5e6cf63e9f6eae5797a9d9b849766bfa0c14b78ff9a62d20f161894a2a89013b431ce3d54d731dd3c3eb575ea95eb5fdfa611ddd5ee64ce163f51a737a2753c70c551d8c7d0bb00243a1b40d0b72e60527825ad06c9bb50e3fb96f236b49f7118717a5513185caf85c91c39b72d)) C C) (q (D 0x678cc) C C (u (H 0x124c6479d71ae6efc3a77f910afa6729e34190b34390dcf83500ddb11f11da13fded51db303d63b61ce2f32e3796ed0b154c21f25a2ed91413c6b8eaaae019bcaca03e2a0ac93bba88a2cc40efb6f6a628a9859e3b1ee8fde84609cde8807e36ce4a79a3cc6520956a724b1241d9145de67e584a9e24d68576008bbbc9c863cf774f170d20b47a79304ff191f38ea1fc8e878cea8d048598b2511ee3d73e63fc82ab70b1bdeb8b6c22d5635308f2202e2286de0f8b68d5004176bdd139b0bd5e08b66d45d0a5f752e131c91b12fa1871f32f22d1707ff6609272d4fc0ecbeb88d0bf6462559501077d) (H 0x11ca586a1c78121ceca1c6449efc5fa0753b5f911cbb68a974b4840c89929a9fdb6fb5983ebfc6c8c124eeb371324d0863b31f05f9e5d4f24046c724f52d04339fc34d5e3e3a011286c45ed529605c16f771b2e33d4ad0e56c1e304fe82e713726f8e4bc43b8a098b7e87272d782271a20acc742c4bd539385))))) (C 2310))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T104 : B 17 3047164506 :=
  (u (q C (u (u (u (I 0xb55da57c8b9e7d36f6d0810ace205bd97b3d2e70ce5fda2ad2c5614eae2cbb26894d8129b6d3f7dbbbf7957231c1216591733e3004afc26ec79295600f78788015eebd60ca7d459dd358eb320c2f81aab88bac8f0b55ffceb02fee7b6eba1206c2a5d2b3dab621b237c2c9cb6d5f8dfb8dd01e611d20b042e0ee925c2bc4d19e370d230d7c6644f1087814bf441391d7b1b5dcdf5faac93e86ec94ff0d8cf0fd8d3200980cbd79084e57b0570a65947e5f7c2183b44a0058de0c977ba8f3d111b5983e416ed02ca8583d454654778c10fa6e7511807b) (I 0xa04043b823aecd0beae7c9c27316ef92719bdfb5560b47d00e13ef65e759593f02033b51b1c27f8ac50ba86cf80e248379f6057421fae2bc30b08d483e6dfa8b1e45f95adea8afd54db0007861521a9cbcaf0bb9c2c2fcc004cedd584f5637dc7f3e9a47e8c7c10dc13ea6adbb38031ada4b3caca130d50d11df95ba1aedb56de4e2f3445b315240ead4e07a51876ecde00adf333769faa4333283196ff709b36dc5377f87aee098a22db6457683b4340470e38e826c2ef89e)) D) (u (D 4447) (u (I 0xc5c7f4f2331bd3475210cfffba01261cb6ec962bad368ed184fd3dc75d324d5566af5c9c5490978b4d2837a7549ecf696a09bf1eefe02be3574ca972b50cbc8ec6fb7d7d902be8861a0da1a7e89e273ca916ee9679dbeee5168a7cde4df7ed0cf24f80f21f8938e1bec8743836f94cd5a0550a1296dad094f41308138ef626775b) (H 0x2206a7510761221c566ba171bc0924dd221d393f75971e446fee14afe435934a61ecc15771b9588724a6dde0227f5f824898cdbe9288594c77921363cfc53d9ff35b30a4b870cd6d99199e0e59a308c967f4dc60cea3eeda16d6e7382dcd30a13631df887605a943623675661)))) C C) (q (F 0x46fcbb9fc159ed0da) C C (u (u (u (H 0x1ce552ae9e2d1bfc8477d4c61c3e368e0e230cd551f4cf5a563de6ac871ba36d1a09f45bab8cde6050086e0b267fb5178f9fdb47046b0e94c8d0a4976a209b6904d37f2e2e4adddcf5aef0b29600af84ed661549b654f5771275f2a59352c9624f3f965c10629b49b89068acafb5149e1cf1ec62bbc09272434211896f60ec2ee7547e0f87765293249f425) (H 0x1196d8eaccc7479adb8b39f7cdc88095e9e938f847f5f1002045bc5e6f18a591cc4f45f26865c34588f218daa0f02d773f7623058fff4c218729405de9cf14bbbaef6767a6f778cfbab9f656c6a72f940cbc6f4e277a1cd898a2daf50c131fd91158ae38c09bb4ebe3a1ac1894366287749872463dd95d00d064234eee0732a9e759698dfc09e8353be7db1425)) D) (G 0x5982b143ae578e2d28a876af6fabf720e78aa2660744c5a5a95f36b635a8ac24648062d959f7b2fec7e85581371254744c60f62e1116a7d26f42c8eae7f09140ceb6769eb04cfab64020f628e61643324de1a5da3201ad25b5db22f97539a0557330e6b006b56bb8130d945aa29b73b01720daca01b5a19d747e8e047a69ea6bd40c51a2ca68173231b12a61f699aa9561054c7de0652ec51d2c40c90b48affb229ce45bd30321de5cf32bbaee24232650e43107720b504b54fb7515ae14e066450e85b7c85f31cfdff88dd4fe6f973f4a95146c2002d2d111450ee9d9417a471c5f90d04590778ed3d0db491897fb9812))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T105 : B 17 3047164656 :=
  (u (q C (u (u (u (D 4081) (q (E 0x1da83) D D (u (I 0x53a876c4c449a3be42f2b2c82d535ba069e78d2ad0dfb2e56a06b70488fa68d57c0275bb86409e1e3df314b45d96a57f3b4807bffcad6cc6a206076cac7aae2d19a20007a067ccd7e68131bb3f219feb43b2a78cd5438646ab19bd19cf0d58a4a73b1cf3aa4eacd56928635714f8ddc58106c775d470) (q (F 0x108a16b) (E 25466) (q (J 0x3f19646d4fe390c4caa88fa3e3a4f6cc2a2146b8db30dfb08ba1e0793f9f3a11397720fa3c817a602bae4b9eb141a29acd04e2193af287c428f92a449aff309931668ad7803d9fa72e) (F 0x1450e1) (J 0x205e7c192d5c559323101c8dd482388ba2461e95f961bd30d13c77f87728f5ba0e6fd28f67b09c74cb1d943023fc707c72f19e40a789b70cf) (E 0x25365)) (E 3976))))) D) (u (D 12621) (u (I 0x14a270eb72f2ff4a565e5ebd2947117e6ecc795fbc46144c4c14dea01cbafdc9f3b9d81d6ed08f4d51504aef66defa0f179b44dc56399fd6044d893319c480a1dae214b4c9ce374cd41d3193548597de0cbad0bf8785d2ba3a32714e91da7a11fde4d76c852aad627d9638e929a45f1baddbeb62c68c7ee2ea40fec7e61ccfe526814f8907e7d6c662c665e1bbe79f49b69d3818655ad27da3dc2469de495f9d2ba35f570cc402fa30d1a8ed4faa28d2820ce90ee6e052d2a6e83fe55f25067e1c9f01c0e14559be70aa039eaf78dd867a0fa8c1c6a0acbad71111) (H 0x25ea59374db3962849e75d492ec4814facd3e0a057aacec427a162b48a2b9ceb75183fda0e597194a4c89b5e94210f864a1a09c0ad06c9a3e2a1113860e35922a9e95c964967c4234b523ed7b974bb5b81ab660d7836ad18312f88f5c5437f5c61fc00c0a8d3a213d18ea06fb1228cd390278204da37563d718fb623c75ca1703de8ceda498f62ef41621e2d545d7da3e3b3d05059ba4b8)))) C C) (q (E 0x1514691f68f) C C (u (u (u (D 4081) (q (F 0x1b185d6742) D D (u (H 0x3df4ffe1e22e3c42a82cfe9ac0ca6a7da26e82ff587669cbf6d3b141d1f8a006639f5c9e8bb082a109d73ba2f985c2f88b147e03c982bef7016ee775bf3e31c432b33610ede0f33e96b50a0676cc770416aeb2da41268bcd15b693cfb8b2f9bbc2875c5d4269dd56e2a258a) (J 0x1416a11da0904d09b527f93577772473cecb68deb58830fafe7474699e71632e32c16f205b54733712bdd98963e769d309385ad69248211dfc1c7b0e7703de03320191aef6ea34eb84c789bb7bca3916622936b747f26b847d895d699b553b0bc13e5107981059dda3ff28bab7bd70d09b0d54b7a700c2c8b62c63b6fe7db18d264fc816b492b0f39ddaa2a6d4125838f2195f1b39ccc41e77813154c81b68fdf5fe439a635570fdf76482ebe90533754dcff66eaad8141ba38d9ff25e986e2e5e2849faaed32e925b695d08d84645286e5d9955c)))) D) (u (D 2690) (u (H 0xfe721c4394e01ffb4058c1206cd2591a2cc5616edca2b544912afff5ac4f4ca9c4a547d5c019c785e3b2f29428db6d110a5cc6a99294bb334e345c8c582f4545b506d307b75bc9b65f45b46dde48435660fb4e137f1d389527d13112154b48d8185e00fd42ae740d75bad7b8ef98042c09631962f282313d6e840c8a4da49c07969af4d20ed99fa35452c47eae572b2e64aa9a2a) (H 0xd6bfab7b5d2b6881a5564beb53b65d10361fc08e9e378c3b50bc9b8df4ce1c62c52d9c7e803c27118afae3152cd30ccbe657a758110a96de8e2ca288ea352d2b8551ed8c15609f7b64adcf8cbf158ef95d26d7b6b927bd34276adb8f36865f7dec82fd3d3121ae4aa9))))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T106 : B 17 3047203066 :=
  (u (q C (u (u (u (J 0x3788343acc2dd3b287ba8b5c2a8b3be4629fc28c9a158c167e3e5330a42346c552b169f2c6d78a1fa040e7057e039fd713114cc8e495891b4915fee8eb01ca28e00b4920a85e870fdccf4f3248592fbfac8d22d9dd9262880f3f8667d592bd924d1617116acff4fa487adb74da6b2ed8bbb62c27ac8944254ace1ab802d3907156cf3fd90b3c6533943f228c013f99a59adfeb645d78f5a624fd8520f0672d711f107223bf8466905ba273894d2cb19897ff8b1c861a478283faf92146dc420fa71c0c33157e7f72a614d02b6d4614842fc47674714739609b894c6017a05f48ca0c1093ffcf0ae) (q (F 0x243d185) D D (J 0x455e4f3b03291bd84bd1f4c00e2268f3c147779e945c039a0425eac2cd02ea9799cb16a51ead04aafcfaf28bd8ddda175beda7eee336f23fadc6f9ac476a4bb47ff8d4dcaa6a166818dcc27efdfc7869da118535ce344e64c9f91d6224c1a46bfb2aaf5c9c876e75a0f63e24f8972eaa41ff54fdccaae2ad0afa774237f35a1a2b20ef8e47069702d14a7ec6516b381ff0d96f0112965c4bfb8880306936087644d57343a440edc303cabcd55f46732f55ec595f6676fbf9d5307713d90de01a60563ec9ffc901429e003bad8984ea26b2b315395f1c61dc98bc74d5a749c97eb4239fa45710cdb554e47ec3f305))) D) (I 0x374ce1bb2d1952d1b9be4af89cc23bc122cddf70b2057ab8b50d9dab86a06210e3b012348e12c4cfdc8e95e81617e800b7624811bee37fa3a902b3a69161dd967a67557b56325f1e3330f01edcbd147baeb5547a8d81bfeed1683b0b9f5564cbe15c64ffe79c28472ebb8dc88392581e1ecca548f79bc061a0bd4affaab6a74f207e1c6b18c64221f4516a24edd2e8d569146a4d7fffe18bb2b5bf4cd2291795bbb18100a058d2e5a0cf0e7f12717f5259f937115505b0acedcf9832be04776157b9621786aafdba2b0ec0b3aa30645209a7a91c9acdb27f05d68a59d6e5f9c93fafe088a19bdf653ca3741efd90882a1c1a1dd30d67e93c7ab6988bc1a5efd31893e8b7547)) C C) (q (I 0x1f8a200fc368e77ff7ac2c73fa71b118a75c75d9b96379a) C C (u (u (u (J 0x2ec7197ece21b6766bf7c1b4e43fbbf4d7da1574af2481ff5646fe4a5073e349a521ec66afd201ad2cef0bca02c58bd81ac2ef7316fab8db03e7159b1ab7007a59f14c9a72eaad8b2289eba7e04b40b3356dab9451de824ed247e17f297a175a2032bc5d048b6d57e7fa3963fe30f1e4ddedd020051a9806b92de41ba1719b1433d314a875f71ec604a9643e7251d2141b0fe1f7245d) (K 0xc13962e0143c91d358db15dfdae3afe7a31f9bd6daf22ef7a650a1eaf378757481ba966fa16f82e41f0dd74010e424da0cef2566513d7abddf4106fc853ad5f48666986658bb6ad8093f3c68936ec302737c9c4446e7ae7116df424e636fad114b5b9b6cde09eb3d3ffa4bc3180348eee20bc4f4a590fd925a9173eb5c584072255d6b5aa804af2deb9af12a1477d3f37083d0aaf338a2)) D) (H 0x126e0881c7abb994558950b42e4827df22506e7cc4e07f5ee5854d2e57466dc911d25056b590cd439a49a0b3be4088f2453feca275d729edcffec75034c53df22f75e7c5c29692b7bc030081fd0e614d9dabe33834840a28128f6b4711ed71d05e783b9ab9de347aca26a71dfb6a73be1a5889aea398b35d9f2de1316b3d81ba98e7bda2052bb3fc9a630ec93a17b74e8a3edfba6fd5f658d9fbc17c21c08c2a404223eed4bcef296a674185a))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T107 : B 13 11903146 :=
  (q (C 0xcb3a53f0) (q (D 0x245321) (q (G 0x32f4301ee66cf2f16182227a538364e405ce737adcd91d08ec6ce4bd45451ecbae9df441e73732b8e445112cef9474c28d9e034d4cfec0db69bba9170a0aa37cd2eb09b46bbf039efb4db0ed3b1eb2b6079cbe50e45a1e4ac16e9e4634d02e4af81232c1820bdc0134117c56440e0a09901f6e0828d221c08045900006598976effcc99474b09117b7f73df696ec68f582f34bc83cbec5848d2f994ec018ae8db286d7f4187afca7e8abd2497b7ba9d79e6fe69478c0e2063ee5898fa72703c7fa1b1ef4ef81a2e9291eb4175c39e5051a9d7515ced3a20637e4b70e3a6f9d99c13159c3ddc2625cb95f3f9b26584dd94deab6b4f3b3d79e684304f3b40555) C (u C (u (H 0x1480316505d60123b1a47d805af82ede40ce98dc6c8871e65b298aa5b298abc7a5989ca0bcc93e1661f2ea7e16f4b36f6bb013e4b585cd98e8ac728c97f3912d553a1e7c5e4b8f16039bc60058d813c6d8a572966d3dffbd0996d0a02f9209b964737874c1d91b2f4be350445fd7e16e4f209aa3542e2ce5f3bc8f2364b1478e8f71e1635fdac925bf914880cef9a60c734959b235582756fb2f1e94e1a9acec0f13364c0c5e4482e49084b511526991d09b6d37a17dc17bf5e4f31fc86d8ef2cab1a1a1c2560e5c84ddb562ea675ca83b3e1ec9480c77961d30e07e) (q (I 0x33f81a41c9820492a04fae81707a15986ad4d9c130e027b0611a620191bc03b1439f3a456334605a51c) C C (u (J 0x5236fea9235504bfcc7ab83cac74b65e17d5a93bc8f32e61262fd0410c3eea18f62205a2e5ac6d8a9522a00e56068999ae5ea1a4b579a7b05b66c6093dfa27738df3ba776fce65d67b4756b6e18d361eafaf8ea6d0cb5d57f86ade8a92168950f20145a8a071bc524daa59c0dd21be265f0650c63dec01b18b6dfeaeb08b3f57d24b25c41c596031e9d89bebd8c99a3d7651ff6244128786e39d71102a0eec89180aebe27904348ddf5452ac11e6eb) (J 0x3c8b5843220791d409d41226df0e14abccfa4e483bb3a21d61120676e7db76fc1ff70fe0842c32c4c358ab0f204c5cb18d1c373f82593cadea421ef4b46d5a0d6e9d1806f76c973a5f0b96823fd44c55a96f19b4d451f5065b928fee4a8fb725a02f22534c9f09cbb3a3dc89eb4a82abac31ebe7f7ec262dc1a6b7a4a2a38c17fa040dc09a))))) (C 4746)) C C) (C 0x5010858) (q (C 0x333507) (C 9494) (E 0x131c6a0c17475) (q (H 0x2149e5af33e12972e86942209ec86761b34703a664e462f24eef019656524f4eedf8bec315708b3a8f09b1aa5d350b2f400348588f730cacfa1c319171efd997c1f8aa19e0796a4faed48a101802445a58993e13398d8d6e72017666f47a11ccb8f423882183aa5c0330ee9ac5a82202e9a20e64cfa886c3509bd56d92efcb41e0bdf2cdfa12d6e10c101250621b2ada099605b6fcc0eb0c265dda85c683a51b85d668ae9c7d8453a0cd1169f1e79b2aadda807f08ddc2b3a05c7df3c2bbb37ee2aa3d97fdd53b039cfd36ef410065ad880ae6be9feb00e379) C (G 0x75fd98b60a82a805792c2bb98e0df16d624bdd88fcc67609fbfc481fbd108e2453a1caffa0a527449f0013fa3bb47784e5dbd3fe6220b23435f7c795646aa8d60a9d9f2e6d53344360746f4dabc1d59fa52e9bbf2fb03f279b3beea3f0795a9dfdd08a59e003e1ede9695038d36125768e5ae3bb8d189c0645cf7d9fc722baef2c0182782372f8fc1ecc5ef4c4277b60d7ca42952dd043fcdc027d05c28dc65a9f0541fc9581360c4cd4a7c85e) (C 5632))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T108 : B 9 46496 :=
  (q (u (q (u (q (C 0x9af92e8b4) (q (E 0x6421f92b8) T102 C C) (C 0x7e34a9) (q (C 0x35038) (C 4241) (C 71726) T103)) C) A (u C (q (C 0x120385183) (q (D 0x4fb73f) (q (u (u (H 0x222c78a274478775234993a08f42420df581c39c27edadce002bc969cd16922b67353a6f6c9524540229b10eb772d49d747246f3dd36dc19f47a410d605183529d47201f2aab7cbb6be3ae49f2777876c8ea5f7c2576c93a516732808e4685f2dfba1b67914efb11ee44e2ec49e0c90a6b1a9ec1756b40d76fcb2e01342396a4bb59bbf31697bea9cf08441126fe65b7b8ab0bc14bf7da3838aacfb0e3ddd279569776853447758be09a8909db3e591de571d762d2268ff09062277afd0c5b212cd0328ff8477b778f25946f522c1673440aa19dacd6e4d1eaf7ac4ba87e1999bb5e8bf89f6ad09ea950f795ba4ce) (G 0xa7eb07f0a853b91cb93db2262aa4c98dc84d3a3852e3f6cf3b7928d920adaf03e52e2596e31205074cbe8fcfa7a514f3396d2a86d8345968258aefc4ea50aeb623090d844f2c2b446b8c57216a9f5b44b31eec63d812062dbf8e0d62075f4fb2c7604467d15456cfcf22864424050e78582d575b7257fc5798ee823cfcb588b643d5e7f2360ed3572bebfc087c4745068779d8ffa17701b328db293d73f8179ed13c7bb8854370067365d936ce8962ac7feb3c2a5ae4b7d46b7699ea44da483604dcd08350983d02d6d4632989dd6d0170d1b918)) C) C (u C T104) (C 2310)) C C) (C 0x7e34a9) (q (C 0x225315) (C 46201) (C 14376) (q (u T105 C) C (F 0x24498b959d8e6d7adbcda220a04e0c591c7d82fe1f12609613c2019ca09441c7c628caa5f22adc6919ccd78f10b3d4c07dd9effd11cecfa6af1342d36f13de9bc850cca504effa05265bf606c93fc17ea4b183c534c27b22ffeb5ff) (C 2310))))) (C 0x3fc5566a)) A) A (u A (q (u (q (E 0x40121a1adec73172a8b0ea) (q (G 0x913987c137410d22c7) (q (H 0xdb7dd9096230258988828ad5afb93b2261cd8d9aed3e05ff9d755ddf769016dde53f8b799338e696c5a84cf53e138acc39f7614d62cb4b7358d5f63b0e8d2c3f17fd91e1a3357d01781ee504001fb4adfd2014f544406c8d8a8c9f2d5138cf53ae61955e783772a22739aa32a35a356a1f3662fff1e2ec2873da87be140fcb41723a1e0f401cf3ca883c512cb78fcd6c714e56086ca60be822fb9b7e18976d755d29a550fcf216cb268489063fe9fcdd3c3e7dfc1dded027365db831d849a6559eb38c35e507fc9978428d3a7ea7d7d4ba43a563b683ba76fde065b469bec1fd6577d8f8f5731fef5d71ea0551009bdf574) C (u C (u (H 0x31d0f6ec18ac310b557fb67e69cb3918ea37d838b0f9e851c378c89f2637746b0036e4a38438dafab30fe036dfc60ead8b45f628083b24370c0154952676918e474e0d73f33d30fbc7bfd8075a1ae4db8d8be39e3df65b26bd66afb865c68ed22315b36f6ed9fc2fe0eb610eb9405e373d7bce153d00936b9a25c8b4b4555577003065517b86375fde328b2c3b72e87b7fe3b9f7ae94dbbff3e4ca70835a4fc6459bb57d9e186b96c359136284bd8f40506f06582cc2b4d064283e6) (H 0x1cc3d7c7ba384e318f7e0ac870bb41dbacf5170fccf5d1d9a759b44102cecd2dfcb8b6655f4fb67ff86f3f944c6645b9c52830856f838afa7d666e2cc0204ce9a0815420ec9ea107f3e149003c40ac798db5c28fefe63de08cc2443c605fe6607d3d25609627687af293ca06aa89260f1b4c1bb5c1416c0ab0aa4ac9fff28abfbd6e130e5a52cb18de2a27449e8124d03782939e579b380b5633e9))) (F 0x2b0cfd558fba1afa1966651)) C C) (D 0x20365a682) (q (D 0x2d05767) (D 71584) (F 0x3c33db5acba9618b) (q (u (u (G 0xba2ab93c2ed97f19d8d9c39571e0c9b4c0881ed6b1a2591ac09547c050788ef6b6acafaf6ca75cc50d9372dbc137d0e0672ce6b3427f5ef579250e63f901f1a9ad947b579e5f75eb4903493238daba2cc9bee506f2c8247178093feb934542db19c87b2c8098688e5c8d7a9fa26dddd664c3607b8e88bc04cdfc5a989a909097e910f51e9510b1eb44836e8dd0a53f61f142ec1993d71d86eecb6279eaf04d4c9384e4db5d2b85d83dc806b41fe99ef2a8bba9a05ea92fb9eef9571336b33497bddb4d8398c40a8224c57c7de80173585b2b3b1d4bf291d432f493f509e404f9b8cc4ee430cf71b9deb5e27b8f438bb) (q (H 0x27d727d0345025a8807042f23bec54eaf7123f381f1efe1e367) C C (I 0x34d8f4b1d221cfb0e5ca48dca072eb96cb7d5f17ecb02fdaafccb33275d6f659403c89796d2a56045a596653b495338eedcaf589a019db041c76ec921af5e494ca9a179b229bc5dccc893c8281dff661f440b6f9d32796a7d77ebefb9749f63c7c7bc197f96948eb18e6251dd4d7856698ab398d1f0c90d9676c0abdb952218d86386ad3324082a19c39ff963ecc114c3dc24a3fcf4cf9b4df0958062dfee2bb81a7510abbbce3023ca4dd541807112db1c17ec2ee1c66a5f4ca7c87b04c475877d8e50750e3521b81617883cb7aea70ac907a66cdc4ff60c00bdd16f8adbc0994080776108bfb42816ce4c4caec641368e1a7f687a8ef827198a9cf68e76a1c16f5b2d5a983ee0cec414a98b484dc15c2818a7b3a755bdf52055f6355d1b965c73129e971910c4bc54e042a8c63a2))) C) C (u C T106) (E 0xac868b)))) C) A (u C T107) (C 0xb0f2bc8f869))) (A 2654))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T109 : B 11 744096 :=
  (q (u (q (C 0x37e78e5) (G 0x40465028b3395d98a0f71dc872585e8ca01d6821aaa336233384ea79e2ce5ce8db76f0d1eab2c9920479c28b42b5de42961ef9be544a1343083d79bb7de186892ba198e7fbcb4d9d2ea5f59aa7c65a2d7cdfc4a46cc1a7e3433c4d91070a0863e1a09085907d147eece534f2e96832306722dfed1fb247d4e307e9f8d9167ef3f6fabafd8c1864a588406052f46d460f8d83af806c230dbecfe711a9e6900c733) (D 0x241c8868) (G 0xfb36600910fd9b97f0ba845eab4f9ad0e2e9eb429f88941ac365fa1f2025853885d88e2489c8a3b1fe9adb782322aa02864f6b466ca17c7f57a95fed7ceeb3d9d3b1f6336aa8bc034602dfb9a7c4eb57a1f1c2d9f71ea7bbcac9c3a17ac585af8545763e6b6712aee728386bbc4e422c543121ac6f2c51f3db5152d489166fb65de02befc78f51a36d8e72481cd12ceabdfd09f7ed55cd125d1417ec044a37c67a7461805f20d273535f1f61014f14b985a6fd06d0490ed25c9ba55a3a6a39927cfd98b1b93ea86f3e707c23ad4806dbfd0576e275c7da8219f59d994ca468921b11eed9522e795e1eec859d8159507281f55b154a1818e34ce1ed343d770e15f193d817d74788c)) C) A (u C (q (E 0x637d70b1d3) (q (E 0xa90c4bf7f8e253b) (q (u (u (I 0x4724d488803545484912d727b824ab04b4b91adcad1996e515a9a041e8e56ab656a0871556915437181da6df498db8930817398a51bc23f5769b92c61149e32dd353eb0ab4c62904584432368f6ce55549ccc0f2a51f29843df3fa78c7879ce26eee558cab699d18003f23cdb9968cd8b5e6d76acf955d4fa2b0393151bbb1aaa9c1fd78694fb6c3ab0aff6f8faa7c3c90dd1347f342be857167fcc06a224a3bc95a069ee6beae9ea5691dc72a38e880c2ebfc8e46891542939c3b80b2955171e7ef8ca2572) (I 0x122162a8192ab1062ff7d0c339a3ef8635478ed38daecd62433bf7583785838a4ea564f177eca39acee0aa7e67cf70399b1032e60f1e4f7fe40d2fb72d7cc7691b9289eacbd9e997472069e442fe765059dffce5e56b91df38c7577910ed269116f6a36c2c7a73e0a48b09cedd8bd5bf9d7a1bb9f2a3b891ba759a087583b83fa10d39a7dfd1bc71df205b014f1b7c72e79530de5324f3aef3d0d1d95f3e6e6529dfc43be594bc53d5839f94c41348c29ae9043990262b311717a4c1009ef3ea87949d36056d9c4d7d910d9f8e6662608e812852917fbae19fcff788fe8f7ab5674c01e37a20647a04cce717dd5bce8ce922c20aa5)) C) C (u C (u (I 0x21453a51b6ab712e1f8bbcb9daca2a25ac581db6be77641a25379124b22d2b96e352f5661ff3dd384a3c237ac564a107215a1b379ebfbcc8cf1493d2a7b99f77744d844d34adda4a40af7f2e7fe9f8458c2b7097fa99d281a6bebc1d2fbee4572bde73ed74b89a855c1e930016a26690160137f441c73a6b5477cf5e5960a436d662fce5941986a0732d9cde67f7c87eee9f71766b7c4367ba4f1ab080ea828416e9f3f56b13ea108d) (I 0xa59ab462dd7ed53427d989359593baeefcc118c0ac9ecd0e1490299558a4a4d26d6c28116f674df75eeb62e7338e8000efe35fae88f4e567c8078957a8ad58ca353aaf6f0693686f9015fd140b26bd7bd600a5e4fd979b09a60bbfc3d2f54f9fd552ae09760a1d2b7d813c226ecf4a875210cc19cf9fa822e1d10d75cdb268a8bf0e055c20ed31934))) (C 8583)) C C) (C 8122) (F 0x29f3c5d6b5e06ce223ac5ef34e268f8ef5a40edd4158656829bf7cb2dbecb6d067eb83a74bd50b8c01f1794aca74fd75b4f0afeababa9959276776ddca561c87266329df5b4d70cf15a42a9c176a76e22f39d3b5f9))) (D 0x356bbe6cbc17f))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T110 : B 5 181 :=
  (q (q (u (D 0x3048aa70cdbdad12ad971428be50def95023d81668bc84cfcc60e81f55f2b582a75180b82b33) (u (M 0x1384d56cc1ae17098f8ed56bb758061f60dd3d8ae334093791b9858f3c1c1584dd741dab9ac420b7b291d6c81e910fccba844b69b0f62a248fbc05b54ec82a9b33d5b60b3a917361eac883262c61878af945b39249bdd2315db303c5642541d4e54501809c96bb5236192b939790034dfb1938e541d0ef41302603d22872745e09087884c23d99d5fa734040e31091f4db2c1c3252085ad2b36b2b8c0063afdfc) (q (u (q (u T100 C) A (u C T101) (K 0xf33bd01594eca3b2f0e39ef6f22659922e7504dbd2bdd2be3eaa30406ce8b9df1580ebf0b7b3fd06127b0d9fc84e1ed9b6711a731bd550967413231b5655848f4d1acfb541ff74bd6685516c84d843de75a19fce5f6d9ec3226337e1f6804e009fc14952e196262c09c6eee3f417aa6cedd88fe886a5f8407a74ca12c21f27859a23a89920ebfeb510352b087b8d0bcbee4c9c1fe919da1a344e5c83de6df8e7648ce1f5b0263bc1b3730323614d56050)) A) A (G 0xc849bad85d4501f10b5646605f39c49560ee8d8fe064f8e906c9afd63fff227dd6f584cb5af41c1971a6d8bb59f37e2ada476b1ceaece887da5df789e6788a5992a3ed4750ccc3050f0dfca89ace6e487ff8c7c1edf0272749be440a511d1e11156454d7e6c0dadae085930e7f0ebaa4ec04f046ccad8f4fa0de8f30692d847a9d48c66beaf0cc22268d235306ac5f8) (J 0x4cea80f1cec6dfe1372c04fff8d32eb96a10950ee12e931a1dc7e0bf3fa125f87d1205f8ef21cf9dd1e68d301ba4d680ca0a8e96503a21506814f30827316dcb4664d70f4362b3e9d1fce7e3dc2e02234ac32dbb)))) A (E 0x439212d29eaaef7bb30791f31400af4d8a1) (K 0x396f8e50a08988d0bbed599294829a17aa4954d719bf4cd324749dfa2b88440acbdc4fb3c28eb1b4e968b449e74e75ee8a8f9735439a5e7e7c58727a5bea73b05df39904c818fbcb4e0f312ad4577813510f9e5b7bc1b93f69c2b461de8cfb47fa87543c4dbfab0add232c8748f0db8425d45669ac26daaa409f79566df801b818f52a6bb15341b409e0f51a22b24dc351db716a45374715cbf70b70482759e653af891b6f684d5e17fd3dd6be78dd830b44d3d0d6b0e57383154b6b57f830cccd1c5e7)) (E 0x15acf3b734bb4c176eed6660892e4fc3019a113dd4f8d0ea730f138ba3a3f8338844fc92f4bfb62b0880ccb241a1) (q A A (u (u T108 A) (u (G 0x10a00d7032a31605e6e30e75) (q (u T109 A) A (A 20453) (A 2654)))) A) (q (H 0xfc3ba05357129880f346d810c196efb173d3076456198180330ad732078ba0b2ae422aec148a368cf00929ec7165687c84ee1ae65446c1621258ba9773b0c133115453b330331f16cb61a3e94c9ead0cff84cf7) A (u (E 0x88db1e00706103d0ce23073ec6a2f595342f97ba2416c57ab1b677d14f0dfb5c1825e35cd82c5c1b9265f034c02144) (L 0x995da1a1d4d56af907b8e9f10400485cea03d236940f9c9868739a02e9ec6df52935a9c1c58a8bfa923ae70536da45d219105574b1f723ceac1df038f65e6ccce4be806fd5e6296df90f39e7902265b5203f215a213ada7e2fc020906dc0cb5de0994296cfa7b0755bf2a2a37aa06336afa9748d0c0fd219f5df50f98a3a53e6b73881413854b19834689032bb79a545a342732105be43d6666e6f4d768f104c107aba9d4ac523b91e27a131278664da6ead923eb58016282993f068dcd67229f3ada7ba09171f7398c6e12a910e0e5087900b5e3cc7f5f221dc990c3bdd5a72eba6409b520d1de1c0f74ffefa302fe1886391f0c8fba537bc52f4f79096e88ea9117ed7348721303fc10c75b3023c98dc7281061093664eeb3fa4518849)) (I 0x4e32e033d0a36a1dd13e44bdf039d7d624bd045507e9421a51fd566e8cb77b3c6aae044dbc4df3ac71855e2ceb4a792298c9a11a2bc5b2d416d7c0b158a4b743d2722f140b02ca6f468df961512d81a6edd7d2277af9ffaeac96e586a352fc2b56c2c9d394b9e292c58264c36699a63c86f47cbcd20373ee180219a769307371546bdc7438)))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T111 : B 9 48896 :=
  (q (u (q (G 0x2bdb1c70ea188689d6a193a0cf214c95e017db8a2af2db42f32b9f6cc970bed249ced13320afc70327029d4cf22c2c18d1eb9ee77683c96ec2e3e363bc26dc31eff17efd4a65462fc3a64e7e5a5ae0095668d0956d69a530352e9adc14daffdfd5a3f797e652f962321d182b648) A (u C (q (C 0xd5357) (q (C 4241) (q (G 0x4507981d7e7138e1ec58e2d7e5214d6362fe9b4abdf41e226796cf8e4b7a4e2ea476fee9793edd64d80593fe8405babfebb61df8814d6973271be41ce1b5c808680476275893e53bfa2641d846f811839d4f22f) C (G 0x7afd288b2c0b5db5a7f452aa790766899ea6554b98d6859c6f302f5ed7d3f6abf2b697291b22dfbc466e9514dad3f7d344d3289625badc0354712b17bcf61f90f68a7145c2703780588d03bc53b2666e2bfbbfd9b780a8491d3e5f037df2115cd5507a5eff4be1ddc05981699f8ae4e83ade0e0b4743e090cc682480fc45c29e251592bcc18111416419dd9bf730fdd2dfe5c659b684ba2703c420961c200dd2501d1089ebbbf941c29f49d034571a250f18e485a5137582059b106cb07d7d5a69dc0b142c833402b974a9040684cc9b298cf9c512f5) (C 2310)) C C) (C 0x98874) (q (C 2293) (C 2293) (C 2293) (q (G 0x41a89280137400c76b13922a98cbaaa7672f96320a27f5c915e3f6341e0353c536c6529fa20c83b08c21909cee03021e68de388633978f17cef6f413b24c3b6635ddeb51f818cf7eb3b9bcff629a0589bea116cc1cd3109dd7faaf4f8d0704abe7f02fb88959e3f528db08458360701b1729869c49bee85c0f1fb9dc44b2db18e2c65a9a4ef1f96477c7) C (G 0x3c2d921eef52dfa21d88d661646a7e14176a695a3acc547f7353e2745da8a7c652284d5547396e97f4d98285bc6639058ee203a7d9e1bfa634fd9f891999090c33b9c113bb6b3a4906ddb29533ed8b27c45330febf15a43e3434d4b6dab45d620485e5fb92de2f6a2739b85a99ee00f6ff37c07300ab2991fc240c9a398d28aeef8914379b3ffbbeebdab02460fac5f1ec8106338149132eea9d258d4acaace607424e077f5fecdb1bba3934f72240d97c3a4d7673f0d57fe35f5cf65ded6c1cc8acc5941ee99a44ef7d6d23d) (C 2310))))) (A 3161)) A) A (u A (q (u (q (C 0x1d312) (G 0x16b3e221ca397837959bfd92b720c041e7add9f3ac1ef6d1a4a01c86bcdbcfc560adae02aad2894f31e4077a0cee0f739e610d18bf03b01bb8e7c85ea0ca4c0af754810052f29596e630964b32f0dd4cd9390e122be78ab4d4153d64e3d2f679fef0ae51fa12ae149b83145c08045cdf2b1760bf54ab62e8f1a3fae0dd2c9f6bfa4b9586c06bc7a4280c91e21a9b4089bbcfa8a438a0075f763ba724cd384d288a2b0d03eab0e55a) (C 0xb104eb) (G 0x1142cf04c852e4213efda7b5282f3080b51911e6d66ba6bbdcb8940e85d6fae8cc41b4bb41561b8e0000d0f0d0dfe2ea8f653f7a7075f10540b3d545cf2110e0cd0fb7548f62a84f7be29ca27185e7363ae90fd8e7a4a76086d335cc2a335354224568dd39f3d57ea9b320ae02567a372ecbc0ede8912077ead880ed15f110eeb238099d553b61425258d874ee30b1201e2ed868fb2a611cc6698d5f4cbe7dd989676a9ea305a67fb6fbfc35a400403afb358ef63d027110d34108a07e481ca85466e916f)) C) A (u C (q (C 0xd5357) (q (C 2293) (q (K 0x14e51fd7d2bef6fe5958e9284603f2e19f998be203de5889819ede381c44de6d09cafad59352a5c3e609f11361995720d5c4c1e61d9e7cc69333dfa841ae96ae139948b660f29a8b7d833876b6b9c5d9a078b92399b46071ef) C (G 0x59c63f985582e807c64c4e9c682bd4747d4d6c283a5566efea9cd57bbfbbacd77ea1af6e12ba4f781e82d94ae115a4a571cf33bf0faaf3a9d12f7027d917606f884aef8537ed8ef17176e9209a3e26c7c7fb61bcf1543f1ec32bd07b134cb39cd09621cdfe7484bed78af085c5cb4e7d9bf786f09a2fa0e44a73bcb950a84bef9256adb2bb532e88678c1853cb68485f0f7c9b1459a635dc4d5f78d99afdde83297fc0a8c1cec90b94f827fee47b9b55e612b5547255ccdcb10d2) (C 2310)) C C) (C 0x98874) (C 0x67ac3629b))) (A 3161))) (A 2654))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T112 : B 3 11 :=
  (q T94 (q T96 T110 A (q A A (q (u (I 0xf4223434c8a772b048dd2607e3620a246c76bc46ea8be1f0184710ff60174385ae12b00d20dec24b2a08df386b17f4117ed2ad51d101e0425b1b583b20c60d115137a6b19fe4b6369eb67a8bf80fc628ba05f8dcee68b36353f7784) (u A (q A (u A (q (O 0x3c8d1ce6290071fbd69271d3ad46bc8f9732bbf2dbde562e1c915f949b6b2607f76511414339e4eb236b5d7ebf286e4305ca18) A (C 4989) (u (q (L 0x290560a1cbf553189d338608fa57555cacb08991d9a0e6261b8c2c85e618f335613f56cc2a43e3b13203b1718daf119214b5248c366f26160f54a52f46415da1d450f0bf7e7a77da0907de73f92ae6cc69a44a8eb9ee6bf018fd32b545f) (J 0x42b82ccfbdcb3ff2a2c629beed09c1d685864d680a71b510e6ca1edd93d3459cdcc5d68a6947af6d5fb44dbc64fde8c3b91dd1e7aac0b2cfeabbdb0060ab9a26e8afb95274382907d46479ef69061) (D 0x32f5928f7777) (q (q (P 0xea90e3897e10b7c6bc0fd31f7d7e80a662aeccd8cc73b7550c7dc050a67af5bec724e3b341a566fa1ee9931657839b4183a03d6820c43cab27c110f3635619ea4b42a882f9445df8fcdf111a80d2fc5c8b847db14e180ab7cd347a0b8933a0f6ce8cae050e14f2f85de7e8fa9a61909dd8c62b0f5d9a974732689b430179a9ddd00094b097a6a61b63451) (L 0x10790db17ace191879d758c17b572fc1163588e5c2cef8ae4d06e264c57753325c79bbde897a4183ff8aa033fc) C (C 2310)) (F 0xaf294f8c77a) (C 2293) (G 0x7d00c195ef494d3c3518))) C))) A A))) (u (u (G 0x12d883df6169b757d0daf11fdcf76d48caf5fbde4b) (q (L 0x569c9415788cb23d35ac96fddb307b89b285053ebd6ed6da6954a331baab25122a7b7ecac1af262c1eb85c3d936bb0dc6419251776fac88e7bdbb6c4796f7248b9d9bd1919855eb6c01cf389ea08e40d29925f1cc6e2b9dd2045c76b05957ed6f4c8399cb3482a16b) A (O 0x793e03487e592a04e8fbb1a2cddc43489181da7117385e9cb0b471dc6bf5a0ca8477b3f42a483336c9da2bbaf479bb96044b4986146324db318338a509a37070a5cd4098f552e6fc3784c6b23d38f300ddd98db6c207a223017f9708114c2b92f07c4072985e40de3e2e6b1761c07e44eb1ab8d516953380345ad41060b2598a1d4e350afe478cb82eeb4aa76fd2d9c007800eef0a963667e2b28662664ff51e67db6143ca5cf61bba6a2456fab97210b5a5f82d7f41397409c4c4e21a0b0378c53321b5162cae2de92a) (E 0x1051163d729cb1fb64c3b4b))) A) A (H 0xa7894dad4978dae93be75af8e46a44a088a5fd72e35cc7e7399)) (A 2654))) A (q (A 88578) A (q (q (u (u (q (I 0xcc428399dcac048a9eebd0019f0acb411d2de3507842f5c7af53c5da2df9cd45e3080be7dc8aa14915f7af6ee301b1ac2e068e58924745feac4165e8cfe15bc891a5b4da23cbbdccb1a3d3d3be4679f65) A (I 0xcdec0ec76d5a9cfcfa8f6fe4e74868ed749130f00da9d9bc0b994fdc8dea6c96b20fbf28b2ca4cd7a9b730cfa566d7912a4e0be5d876ef9a6476fd87e12d0a0484816e133e2f8f78e1779014a633926e91cf8041a7c4e50aac23d05adbdbbffed7ec4b38fcd165c5ff7aa120d4336cdaf2cafb51f37c2955b0c07df68283a123a40df97cd65b4f18e32bc813a133c0983667739f66245d0e3dd1479d430b7a6c7f52cc9fbccfe720cc3dc735180f817ee1a4bbb1e03fccac8fb72d2094cc8220ab84f933e58078a645ea0b847a0025541bc93017a69906ae0c52d06122793a3cfc29ed211e618d4626f3624d2e46fb3094be32ea33c62b6ea42a58db006f1748145b0e110dcdee0f9efdd25351c059) (G 0x11097ae216646c209efe54a69a19aaff32627ae358bb8e215b47c654749c380e8e7cdf057)) A) (I 0x3eb357779c72853b19039c20d77be63f0ecc86c84b85a8e13483b373b5f2217b3b9f42d1fb1988fecc6c50686c0c78780a6f07c7c3b2a379612ad69278585455ce93dafa05ef67ed55249c0ba13de309172ecddbbb539dd3c4ceb6ff764a9cd6f6632afd860ca1cb71da9e408315a20e1cfdaf7f53ba49a45ab03991e25e93f5d4a8f3e716dad3ce6338d79c9afa123a998030da3e324436682c9a60aaa7c5fe046001c2e)) (A 67023) A A) (D 0x5d16d5b2be613646315b87e1ef7a5d2b2cc0263a4bb78c51f83758655) (A 0x8ff3897cfc1bb) (C 0x138dbab53d)) (q (q (u (u T111 A) (G 0x3f4ed48e5e148b416887bf9939cdbaa98c81f06272a1573c1f0efb0ea984ff7a6e10903401d0edd48a21572bc92e710e0091599d3a48f8e6ea8ad2df2c355e766c0def35082d54fae2b20db2e1a8a3258d1f116054882cf9a9965ea0fb295fb351ab11efe9c2a08327f9599c673b9b67d45c7c20198a4a6a6c1478e40b1d943ddd41bbf1d2f92f966f7fcaf3aeaf84a330ac2acaaec372829d)) A A A) (I 0x1261e98625c11a35a11c8048cdf346cfd52e926ea53cccf56d89a0b048cfbe1e83918658006b6f505b5f83c00394ff12dcbee7544a1562ebc937ad1d1ddcc36987f90af4d3a4698da2ec704fad3902e5e22cb36f7e8859b3d34adc68b082b7401626026f2a7041cc90d5587828bdae41697dbc1dbc7ec7340f08e8566d0f2034f1eff4abe59508564994b08002012c588ba23d932176651617998395a3f68695062b1b7aeae9f2ca4b7ef6219b3fbb50beaa9684e775262e6bb9521448024cad7ee8dccfa031314f9368f5ef4c0d528eee986afc119c37078846a6c656790) (A 8162) (F 0xb6022d674c72c1a48fa805b1555f6dddd34f437970872115de2b764d70606fe8b2540d00280af02a0703de16563bfdf73bf77cc10bb3c53f65eb2ed5195b2c00))))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 96000000 in
theorem T113 : B 0 0 :=
  (root (u (q T6 (q (q (O 0x811468d75167f18fd71ca012271099f535b76fe3a2ac0980aa27722a9011546f7c96d3a784d58290db207a8d9c8fec9b375d13a3de645b6225eb651b7aeecfe944b2ff46ee4a32eebe0a6803254e2a6b9dc147dc7950d64ea0d8ccb1e7abfbbe9037f9afd753985182a18c562794fc121d8b8b59b4ba9337d590d93adba2c95e823b7454d5be87d06607393f3f1fed82265e2af0e96d939b430b7c381d54fa0a9b34df6d092f9b560cb8f1396288a4df25c306e8a604fe6ec5e9a2e24f0fc29bfefaa487440984f41cefac56555ca2ab5bf13eab8eb59b70a384e857dbf4c49e3173f25e2dafda36fc288c9ecc19a4604b16ae8bea10ab77ff4949b0d9ab57e93aec9b1c10d5a38cc2096b4e37197ec90b80c865cab957301d04909261) A T7 A) T65 A T69) A (q (I 0x1c183a20ba017acdc55f025ee4283a2b5a3bb6458e25c6c20a19b47a4d9b8fbc3bcf) (E 0x130609d18c276) (K 0xdeba82a8a46b8fae199ede1b1a8dfa07a95ca33b5c581e26edb70f18381786fe6e8439b9a2dd95c473e28305850195e99b6c75ff1d6413898f9b231e305fc96bd033a418e716b3a39034e8cab5d54407d0e7f23327029291fa0793eb76a05649ecfd0f019e2c467f7b250bfb2195824cd6d8c6146b92e1c89e80) (q (J 0xc0ece656e37612fd846a95fbb02b384a431c568b764293984fdf8735c9f030b78bf51aa92d8f39fa876d190c7c930a90412f50) A T70 T74))) (q (q (q A A (q (C 0x1154dadea) (q (O 0x5b354b23f8dba1f4d1d96bf5cc010ae46935aa49096fba9c941d34b480b2d3e90acd628bfcc4716566f43751b7b4a98da6d34453954e08bc9148f00c2e0cfdec085bde6625041504d065046e0dabe437ccf9e11567ec142ea8ee069a1b793284fe4d375b0230fe360671a679c7b27b358a2d50651c831f3b176a0f6b2d3ccf107b52e020b24c3be64d25fc7f60de1dac931b54c6b321ed9fa4ff95e1179c6dc43f36c726ec9b0fa873f49bf4b9c6b1268dcf944389dc4fc9605246177bf1b7148f4c487bfaba0b89ab2d2d90a9) A (J 0x8290153721f37425af4c60a8e9605ae443f4c03dbef39ff9af3530458bddaed784ff9a29f0db3401a7df9965c4d57b927d75293c974e8fbadb6bb9bda2e28c5d73e1144b5ebd82693e0c8204b30f94f2a80e3233825e1bb5dac537f84bdd5a6f0499) (F 0x183fd18ab36f2f85229b3352e26fb4b7)) A A) A) T75 A A) A T89 T112)) A)
end PartitionNine.Jet.Harbor

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151173.main) := by
  rintro ⟨ε,he,h0,hb⟩
  obtain ⟨F,P,s⟩ := PartitionNine.PF.pair_of_solution he h0 hb
  exact PartitionNine.PF.no_pair PartitionNine.Jet.Harbor.T113 s
