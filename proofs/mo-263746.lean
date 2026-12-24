import OMAStatements.S_mo_263746
import Mathlib

open OMA.S_mo_263746

namespace OMA.P_mo_263746

variable {K : Type}

theorem f_add_zero (F : DiscreteField K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm]; exact F.zero_add a

theorem f_mul_one (F : DiscreteField K) (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm]; exact F.one_mul a

theorem f_mul_zero (F : DiscreteField K) (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 : F.add (F.neg (F.mul a F.zero)) (F.add (F.mul a F.zero) (F.mul a F.zero))
      = F.add (F.neg (F.mul a F.zero)) (F.mul a F.zero) := by rw [h]
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2

theorem f_zero_mul (F : DiscreteField K) (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm]; exact f_mul_zero F a

theorem f_right_distrib (F : DiscreteField K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

def ringOf (F : DiscreteField K) : CommRing K where
  zero := F.zero
  one := F.one
  add := F.add
  neg := F.neg
  mul := F.mul
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := f_add_zero F
  add_comm := F.add_comm
  neg_add_cancel := F.add_left_neg
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := f_mul_one F
  zero_mul := f_zero_mul F
  mul_zero := f_mul_zero F
  left_distrib := F.left_distrib
  right_distrib := f_right_distrib F
  mul_comm := F.mul_comm
  sub := fun a b => F.add a (F.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := @nsmulRec K ⟨F.zero⟩ ⟨F.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec K ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec K ⟨F.zero⟩ ⟨F.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem fsum (F : DiscreteField K) : ∀ (n : Nat) (f : Fin n → K),
    letI := ringOf F; fieldFinSum F n f = ∑ i, f i := by
  letI := ringOf F
  intro n
  induction n with
  | zero => intro f; rw [Fin.sum_univ_zero]; rfl
  | succ n ih =>
    intro f
    rw [Fin.sum_univ_castSucc, ← ih]
    rfl

theorem fpow (F : DiscreteField K) (t : K) : ∀ n : Nat,
    letI := ringOf F; fieldPow F t n = t ^ n := by
  letI := ringOf F
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ← ih]; rfl

def toM {r : Nat} (A : Mat r K) : Matrix (Fin r) (Fin r) K := A

theorem toM_mul (F : DiscreteField K) {r : Nat} (A B : Mat r K) :
    letI := ringOf F; toM (matMulK F A B) = toM A * toM B := by
  letI := ringOf F
  ext i j
  rw [Matrix.mul_apply]
  exact fsum F r _

theorem toM_id (F : DiscreteField K) (r : Nat) :
    letI := ringOf F; toM (matIdK F r) = 1 := by
  letI := ringOf F
  ext i j
  rw [Matrix.one_apply]
  rfl

theorem toM_pow (F : DiscreteField K) {r : Nat} (A : Mat r K) : ∀ n : Nat,
    letI := ringOf F; toM (matPowK F A n) = toM A ^ n := by
  letI := ringOf F
  intro n
  induction n with
  | zero => exact toM_id F r
  | succ n ih =>
    rw [pow_succ', ← ih]
    exact toM_mul F A (matPowK F A n)

theorem toM_trace (F : DiscreteField K) {r : Nat} (A : Mat r K) :
    letI := ringOf F; matTraceK F A = Matrix.trace (toM A) := by
  letI := ringOf F
  exact fsum F r _

theorem hitchin_eq (F : DiscreteField K) (r : Nat) (Φ : Mat r K) (m : Fin r) :
    letI := ringOf F; hitchinMap F r Φ m = Matrix.trace (toM Φ ^ (m.val + 1)) := by
  letI := ringOf F
  unfold hitchinMap
  rw [toM_trace F, toM_pow F]

/-! Laurent series to Hahn series -/

def toH (F : DiscreteField K) (f : LaurentSeries K F) :
    letI := ringOf F; HahnSeries ℤ K :=
  letI := ringOf F
  HahnSeries.ofSuppBddBelow f.coeff ⟨f.minDeg, fun n hn => by
    by_contra h
    exact hn (f.vanish_below n (by omega))⟩

theorem toH_coeff (F : DiscreteField K) (f : LaurentSeries K F) (n : ℤ) :
    letI := ringOf F; (toH F f).coeff n = f.coeff n := rfl

theorem toH_ext (F : DiscreteField K) {f g : LaurentSeries K F} (h : LSEq f g) :
    toH F f = toH F g := by
  letI := ringOf F
  ext n
  exact h n

theorem toH_zero (F : DiscreteField K) : letI := ringOf F; toH F (lsZero F) = 0 := by
  letI := ringOf F
  ext n
  rfl

theorem toH_add (F : DiscreteField K) (f g : LaurentSeries K F) :
    letI := ringOf F; toH F (lsAdd f g) = toH F f + toH F g := by
  letI := ringOf F
  ext n
  rw [HahnSeries.coeff_add]
  rfl

theorem toH_finsum (F : DiscreteField K) : ∀ (n : Nat) (f : Fin n → LaurentSeries K F),
    letI := ringOf F; toH F (lsFinSum F n f) = ∑ i, toH F (f i) := by
  letI := ringOf F
  intro n
  induction n with
  | zero => intro f; rw [Fin.sum_univ_zero]; exact toH_zero F
  | succ n ih =>
    intro f
    rw [Fin.sum_univ_castSucc, ← ih]
    exact toH_add F _ _

theorem toH_one (F : DiscreteField K) : letI := ringOf F; toH F (lsConst F F.one) = 1 := by
  letI := ringOf F
  ext n
  rw [HahnSeries.coeff_one]
  show (if n = 0 then F.one else F.zero) = _
  split_ifs <;> rfl

theorem toH_shiftConst (F : DiscreteField K) (c : K) :
    letI := ringOf F; toH F (lsShift (-1) (lsConst F c)) = HahnSeries.single (-1) c := by
  letI := ringOf F
  ext n
  rw [HahnSeries.coeff_single]
  show (if n - -1 = 0 then c else F.zero) = _
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

theorem convSum_eq (F : DiscreteField K) (f g : LaurentSeries K F) (a n : ℤ) :
    ∀ M : Nat, letI := ringOf F;
      lsConvSum f g a n M = ∑ m ∈ Finset.range M, f.coeff (a + (m : ℤ)) * g.coeff (n - (a + (m : ℤ))) := by
  letI := ringOf F
  intro M
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem toH_mul (F : DiscreteField K) (f g : LaurentSeries K F) :
    letI := ringOf F; toH F (lsMul f g) = toH F f * toH F g := by
  letI := ringOf F
  ext n
  rw [HahnSeries.coeff_mul]
  show (if n < f.minDeg + g.minDeg then F.zero
    else lsConvSum f g f.minDeg n ((n - f.minDeg - g.minDeg).toNat + 1)) = _
  have hf : ∀ i, f.coeff i ≠ 0 → f.minDeg ≤ i := fun i hi => by
    by_contra h; exact hi (f.vanish_below i (by omega))
  have hg : ∀ i, g.coeff i ≠ 0 → g.minDeg ≤ i := fun i hi => by
    by_contra h; exact hi (g.vanish_below i (by omega))
  split_ifs with hlt
  · symm
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal, HahnSeries.mem_support, HahnSeries.mem_support] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    have := hf _ h1
    have := hg _ h2
    exfalso; omega
  · rw [convSum_eq F]
    set a := f.minDeg
    set b := g.minDeg
    set M := (n - a - b).toNat + 1
    have hinj : Set.InjOn (fun m : Nat => (a + (m : ℤ), n - (a + (m : ℤ)))) (Finset.range M) := by
      intro m1 _ m2 _ h
      have := congrArg Prod.fst h
      simp only at this
      omega
    rw [← Finset.sum_image (f := fun p : ℤ × ℤ => f.coeff p.1 * g.coeff p.2) hinj]
    symm
    apply Finset.sum_subset
    · intro p hp
      rw [Finset.mem_antidiagonal, HahnSeries.mem_support, HahnSeries.mem_support] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      have e1 := hf _ h1
      have e2 := hg _ h2
      rw [Finset.mem_image]
      refine ⟨(p.1 - a).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · ext <;> simp only <;> omega
    · intro p hp hnot
      rw [Finset.mem_image] at hp
      obtain ⟨m, _, rfl⟩ := hp
      rw [Finset.mem_antidiagonal, HahnSeries.mem_support, HahnSeries.mem_support] at hnot
      show f.coeff _ * g.coeff _ = 0
      by_cases hx : f.coeff (a + (m : ℤ)) = 0
      · rw [hx, zero_mul]
      by_cases hy : g.coeff (n - (a + (m : ℤ))) = 0
      · rw [hy, mul_zero]
      exfalso
      exact hnot ⟨hx, hy, by simp⟩

def mapH (F : DiscreteField K) {r : Nat} (A : Mat r (LaurentSeries K F)) :
    letI := ringOf F; Matrix (Fin r) (Fin r) (HahnSeries ℤ K) :=
  fun i j => toH F (A i j)

theorem mapH_mul (F : DiscreteField K) {r : Nat} (A B : Mat r (LaurentSeries K F)) :
    letI := ringOf F; mapH F (matMulLS F A B) = mapH F A * mapH F B := by
  letI := ringOf F
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  show toH F (lsFinSum F r _) = _
  rw [toH_finsum F]
  apply Finset.sum_congr rfl
  intro k _
  exact toH_mul F _ _

theorem mapH_ext (F : DiscreteField K) {r : Nat} {A B : Mat r (LaurentSeries K F)}
    (h : MatLSEq A B) : mapH F A = mapH F B := by
  letI := ringOf F
  refine Matrix.ext fun i j => ?_
  exact toH_ext F (h i j)

theorem mapH_id (F : DiscreteField K) (r : Nat) :
    letI := ringOf F; mapH F (matIdLS F r) = 1 := by
  letI := ringOf F
  refine Matrix.ext fun i j => ?_
  rw [Matrix.one_apply]
  show toH F (if i = j then lsConst F F.one else lsZero F) = _
  split_ifs
  · exact toH_one F
  · exact toH_zero F

theorem part3 (F : DiscreteField K) (r : Nat) (hr : 0 < r) :
    ¬ ∃ (Φ_R G Ginv : Mat r (LaurentSeries K F)),
        MatRegular Φ_R ∧
        MatLSEq (matMulLS F G Ginv) (matIdLS F r) ∧
        MatLSEq (matMulLS F Ginv G) (matIdLS F r) ∧
        MatLSEq Φ_R (matMulLS F (matMulLS F G (matUInvScale F (matE00 F r))) Ginv) := by
  letI := ringOf F
  rintro ⟨Φ_R, G, Ginv, hreg, h1, h2, h3⟩
  have e1 := mapH_ext F h1
  have e2 := mapH_ext F h2
  have e3 := mapH_ext F h3
  rw [mapH_mul F, mapH_id F] at e1 e2
  rw [mapH_mul F, mapH_mul F] at e3
  set M := mapH F (matUInvScale F (matE00 F r))
  have htr : Matrix.trace (mapH F Φ_R) = Matrix.trace M := by
    rw [e3, Matrix.trace_mul_comm, ← mul_assoc, e2, one_mul]
  have hc := congrArg (fun x => HahnSeries.coeff x (-1)) htr
  simp only [Matrix.trace, Matrix.diag, HahnSeries.coeff_sum] at hc
  have hl : ∀ i, (mapH F Φ_R i i).coeff (-1) = 0 := fun i => hreg i i (-1) (by omega)
  have hm : ∀ i : Fin r, (M i i).coeff (-1) = if i.val = 0 ∧ i.val = 0 then F.one else F.zero := by
    intro i
    show (toH F (lsShift (-1) (lsConst F (matE00 F r i i)))).coeff (-1) = _
    rw [toH_shiftConst F, HahnSeries.coeff_single_same]
    rfl
  simp only [hl, hm, Finset.sum_const_zero] at hc
  rw [Finset.sum_eq_single ⟨0, hr⟩] at hc
  · simp only [and_self, if_true] at hc
    exact F.zero_ne_one hc
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp only [and_self, this, if_false]
    rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem part4 (F : DiscreteField K) (r : Nat) (hr : 0 < r) :
        (∀ (Φ G Ginv : Mat r K),
          matMulK F G Ginv = matIdK F r →
          matMulK F Ginv G = matIdK F r →
          ∀ m : Fin r, hitchinMap F r (matMulK F (matMulK F G Φ) Ginv) m = hitchinMap F r Φ m) ∧
        (∀ (t : K) (Φ : Mat r K) (m : Fin r),
          hitchinMap F r (matSmulK F t Φ) m = F.mul (fieldPow F t (m.val + 1)) (hitchinMap F r Φ m)) ∧
        (hitchinMap F r (matE00 F r) ⟨0, hr⟩ = F.one ∧
          hitchinMap F r (matZeroK F r) ⟨0, hr⟩ = F.zero) ∧
        ¬ GlobalFunctionRigidity (Mat r K)
            (fun f => f = fun Φ => hitchinMap F r Φ ⟨0, hr⟩) := by
  letI := ringOf F
  have hE : hitchinMap F r (matE00 F r) ⟨0, hr⟩ = F.one := by
    rw [hitchin_eq F]
    simp only [zero_add, pow_one]
    show ∑ i, toM (matE00 F r) i i = F.one
    rw [Finset.sum_eq_single ⟨0, hr⟩]
    · show (if (0:Nat) = 0 ∧ (0:Nat) = 0 then F.one else F.zero) = F.one
      simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      show (if b.val = 0 ∧ b.val = 0 then F.one else F.zero) = F.zero
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hZ : hitchinMap F r (matZeroK F r) ⟨0, hr⟩ = F.zero := by
    rw [hitchin_eq F]
    have : toM (matZeroK F r) = 0 := rfl
    rw [this, zero_pow (by omega), Matrix.trace_zero]
    rfl
  refine ⟨?_, ?_, ⟨hE, hZ⟩, ?_⟩
  · intro Φ G Ginv hGG hGiG m
    have a1 : toM G * toM Ginv = 1 := by rw [← toM_mul F, hGG, toM_id F]
    have a2 : toM Ginv * toM G = 1 := by rw [← toM_mul F, hGiG, toM_id F]
    rw [hitchin_eq F, hitchin_eq F, toM_mul F, toM_mul F]
    have hp : ∀ k : Nat, (toM G * toM Φ * toM Ginv) ^ k = toM G * toM Φ ^ k * toM Ginv := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, mul_one, a1]
      | succ k ih =>
        rw [pow_succ', ih, pow_succ']
        simp only [mul_assoc]
        rw [← mul_assoc (toM Ginv) (toM G), a2, one_mul]
    rw [hp, Matrix.trace_mul_comm, ← mul_assoc, a2, one_mul]
  · intro t Φ m
    rw [hitchin_eq F, hitchin_eq F, fpow F]
    have : toM (matSmulK F t Φ) = t • toM Φ := rfl
    rw [this, smul_pow, Matrix.trace_smul]
    rfl
  · intro h
    have := h _ rfl (matE00 F r) (matZeroK F r)
    rw [hE, hZ] at this
    exact F.zero_ne_one this.symm

def boolField : DiscreteField Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  decEq := inferInstance
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := rfl

end OMA.P_mo_263746

open OMA.P_mo_263746 in
theorem OMA.solution : type_of% @OMA.S_mo_263746.main := by
  refine ⟨⟨Bool, ⟨boolField⟩⟩, ?_⟩
  intro K F
  refine ⟨?_, ?_, fun r hr => part3 F r hr, fun r hr => part4 F r hr, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- part 1
    intro sys hst
    have hscalar : ∀ f : sys.EndE, ∃ c : K, f = sys.smulEnd c sys.idEnd := by
      intro f
      obtain ⟨c, hc⟩ := sys.hasEigenvalue f
      refine ⟨c, ?_⟩
      rcases sys.endTrichotomy (sys.subEnd f (sys.smulEnd c sys.idEnd)) with h | h | ⟨S₁, S₂, hrk, hdeg⟩
      · exact (sys.sub_zero_iff _ _).1 h
      · exact absurd h hc
      · exfalso
        have h1 := hst S₁
        have h2 := hst S₂
        unfold slopeLt at h1 h2
        have hR := sys.bundle.inv.rk_pos
        have hrkZ : ((sys.bundle.subInv S₁).rk : ℤ) + ((sys.bundle.subInv S₂).rk : ℤ)
            = (sys.bundle.inv.rk : ℤ) := by exact_mod_cast hrk
        have e : sys.bundle.inv.deg * ((sys.bundle.subInv S₁).rk : ℤ)
            + sys.bundle.inv.deg * ((sys.bundle.subInv S₂).rk : ℤ)
            = sys.bundle.inv.deg * (sys.bundle.inv.rk : ℤ) := by rw [← mul_add, hrkZ]
        have hpos : (0 : ℤ) < (sys.bundle.inv.rk : ℤ) := by exact_mod_cast hR
        have hm : ((sys.bundle.subInv S₁).deg + (sys.bundle.subInv S₂).deg - sys.bundle.inv.deg)
            * (sys.bundle.inv.rk : ℤ) ≥ 0 := mul_nonneg (by omega) hpos.le
        nlinarith
    refine ⟨hscalar, fun Φ₁ Φ₂ => ⟨?_, ?_⟩⟩
    · rintro ⟨g, hg, hgΦ⟩
      obtain ⟨c, rfl⟩ := hscalar g
      rw [sys.conj_scalar] at hgΦ
      exact hgΦ
    · rintro rfl
      exact ⟨_, sys.one_isIso, sys.conj_scalar _ _ _⟩
  · -- part 2
    rintro N Φ₀ ⟨i, hi⟩ ⟨Φ_R, hreg, heq⟩
    have h1 := heq i (-1)
    rw [hreg i (-1) (by omega)] at h1
    have h2 : (lsShift (-1) (lsConst F (Φ₀ i))).coeff (-1) = Φ₀ i := by
      show (if (-1 : ℤ) - -1 = 0 then Φ₀ i else F.zero) = Φ₀ i
      simp
    exact hi (h1.trans h2).symm
  · -- part 5a
    intro E hgcd
    constructor
    · intro hss S
      have h := hss S
      unfold slopeLe at h
      unfold slopeLt
      rcases lt_or_eq_of_le h with h | h
      · exact h
      · exfalso
        have hlt := E.sub_rk_lt S
        have hpos := (E.subInv S).rk_pos
        have hn := congrArg Int.natAbs h
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hn
        have hd : E.inv.rk ∣ E.inv.deg.natAbs * (E.subInv S).rk :=
          ⟨(E.subInv S).deg.natAbs, by rw [← hn, mul_comm]⟩
        have hd2 := (Nat.Coprime.dvd_mul_left hgcd).1 hd
        have := Nat.le_of_dvd hpos hd2
        omega
    · intro hs S
      exact le_of_lt (hs S)
  · -- part 5b
    intro m k hm
    refine ⟨⟨⟨2 * m, 2 * k, by omega⟩, Unit, fun _ => ⟨m, k, hm⟩, fun _ => by
      show m < 2 * m; omega⟩, rfl, rfl, ?_, ?_⟩
    · intro S
      show k * ((2 * m : Nat) : ℤ) ≤ 2 * k * ((m : Nat) : ℤ)
      push_cast
      exact le_of_eq (by ring)
    · intro h
      have h' := h ()
      change k * ((2 * m : Nat) : ℤ) < 2 * k * ((m : Nat) : ℤ) at h'
      have e : k * ((2 * m : Nat) : ℤ) = 2 * k * ((m : Nat) : ℤ) := by push_cast; ring
      rw [e] at h'
      exact lt_irrefl _ h'
  · -- part 5c
    refine ⟨⟨1, 0, fun _ _ => F.one⟩, ?_, fun h => F.zero_ne_one h.symm⟩
    show ((1 : ℤ) + 0) * ((1 : Nat) : ℤ) < 1 * ((2 : Nat) : ℤ)
    norm_num
  · -- part 6a
    rintro N Φ₀ ⟨i, hi⟩
    have hci : (lsShift 1 (lsShift (-1) (lsConst F (Φ₀ i)))).coeff 0 ≠ F.zero := by
      show (if (0 : ℤ) - 1 - -1 = 0 then Φ₀ i else F.zero) ≠ F.zero
      simpa using hi
    refine ⟨⟨lsShift 1 (lsConst F F.one), fun j => lsShift 1 (lsShift (-1) (lsConst F (Φ₀ j))),
      0, Or.inr ⟨i, hci⟩⟩, ⟨1, fun n => rfl, fun j n => rfl⟩, ⟨?_, ?_, Or.inr ⟨i, hci⟩⟩, ?_⟩
    · intro n hn
      show (if n - 1 = 0 then F.one else F.zero) = F.zero
      rw [if_neg (by omega)]
    · intro j n hn
      show (if n - 1 - -1 = 0 then Φ₀ j else F.zero) = F.zero
      rw [if_neg (by omega)]
    · show (if (0 : ℤ) - 1 = 0 then F.one else F.zero) = F.zero
      rw [if_neg (by omega)]
  · -- part 6b
    intro N p
    obtain ⟨B, hB⟩ := Finite.bddBelow_range (fun i => (p.phi i).minDeg)
    have hBi : ∀ i, B ≤ (p.phi i).minDeg := fun i => hB ⟨i, rfl⟩
    have hbdd : ∃ b : ℤ, ∀ z : ℤ,
        (p.lam.coeff z ≠ F.zero ∨ ∃ i : Fin N, (p.phi i).coeff z ≠ F.zero) → b ≤ z := by
      refine ⟨min p.lam.minDeg B, fun z hz => ?_⟩
      rcases hz with hz | ⟨i, hz⟩
      · have : p.lam.minDeg ≤ z := by
          by_contra h; exact hz (p.lam.vanish_below z (by omega))
        exact le_trans (min_le_left _ _) this
      · have : (p.phi i).minDeg ≤ z := by
          by_contra h; exact hz ((p.phi i).vanish_below z (by omega))
        have := hBi i
        exact le_trans (min_le_right _ _) (by omega)
    obtain ⟨l, hl, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨p.witDeg, p.wit_nonzero⟩
    have hl0 : (lsShift (-l) p.lam).coeff 0 ≠ F.zero ∨
        ∃ i : Fin N, (lsShift (-l) (p.phi i)).coeff 0 ≠ F.zero := by
      show p.lam.coeff (0 - -l) ≠ F.zero ∨ ∃ i : Fin N, (p.phi i).coeff (0 - -l) ≠ F.zero
      rw [show (0 : ℤ) - -l = l by omega]
      exact hl
    refine ⟨⟨lsShift (-l) p.lam, fun i => lsShift (-l) (p.phi i), 0, hl0⟩,
      ⟨-l, fun n => rfl, fun i n => rfl⟩, ⟨?_, ?_, hl0⟩⟩
    · intro n hn
      show p.lam.coeff (n - -l) = F.zero
      by_contra h
      have := hmin (n - -l) (Or.inl h)
      omega
    · intro i n hn
      show (p.phi i).coeff (n - -l) = F.zero
      by_contra h
      have := hmin (n - -l) (Or.inr ⟨i, h⟩)
      omega
