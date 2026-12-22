import OMAStatements.S_mo_364828
import Mathlib

-- Problem: mo-364828
-- Upstream: https://mathoverflow.net/questions/364828
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_364828
open OMA.S_mo_364828
open Finset PowerSeries

lemma fs (n : ℕ) (f : ℕ → ℤ) : finSum n f = ∑ i ∈ range (n+1), f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih]; exact (sum_range_succ _ (n+1)).symm

def enc2 (f : PS2) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk (fun a => PowerSeries.mk (f a))
def enc4 (f : PS4) : PowerSeries (PowerSeries (PowerSeries (PowerSeries ℤ))) :=
  PowerSeries.mk (fun a => PowerSeries.mk (fun b => enc2 (f a b)))

lemma enc2_inj : Function.Injective enc2 := by
  intro f g h
  funext a b
  have e := congrArg (fun x => coeff b (coeff a x)) h
  simpa [enc2] using e
lemma enc4_inj : Function.Injective enc4 := by
  intro f g h
  funext a b c d
  have e := congrArg (fun x => coeff d (coeff c (coeff b (coeff a x)))) h
  simpa [enc4, enc2] using e

lemma enc2_mul (f g : PS2) : enc2 (mul2 f g) = enc2 f * enc2 g := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro b
  simp only [enc2, coeff_mk, mul2, fs, coeff_mul, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma enc4_mul (f g : PS4) : enc4 (mul4 f g) = enc4 f * enc4 g := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro b
  apply PowerSeries.ext
  intro c
  apply PowerSeries.ext
  intro d
  simp only [enc4, enc2, coeff_mk, mul4, fs, coeff_mul, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma comm4 (f g : PS4) : mul4 f g = mul4 g f := by
  apply enc4_inj
  simp [enc4_mul, mul_comm]
lemma assoc4 (f g h : PS4) : mul4 (mul4 f g) h = mul4 f (mul4 g h) := by
  apply enc4_inj
  simp [enc4_mul, mul_assoc]
lemma comm2 (f g : PS2) : mul2 f g = mul2 g f := by
  apply enc2_inj
  simp [enc2_mul, mul_comm]
lemma assoc2 (f g h : PS2) : mul2 (mul2 f g) h = mul2 f (mul2 g h) := by
  apply enc2_inj
  simp [enc2_mul, mul_assoc]


def mono4 (i j k l : ℕ) : PS4 := fun a b c d =>
  if a = i ∧ b = j ∧ c = k ∧ d = l then 1 else 0
def mono2 (i j : ℕ) : PS2 := fun a b => if a = i ∧ b = j then 1 else 0

lemma fs_delta (n k : ℕ) (f : ℕ → ℤ) :
    finSum n (fun i => if i = k then f i else 0) = if k ≤ n then f k else 0 := by
  rw [fs, sum_ite_eq']
  simp

lemma mono4_mul (i j k l : ℕ) (f : PS4) (a b c d : ℕ) :
    mul4 (mono4 i j k l) f a b c d =
      if i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ l ≤ d then f (a-i) (b-j) (c-k) (d-l) else 0 := by
  simp only [mul4, mono4, fs, ite_and, ite_mul, one_mul, zero_mul,
    sum_ite_irrel, sum_ite_eq', mem_range, Nat.lt_succ_iff]
  split_ifs <;> simp_all

lemma mono2_mul (i j : ℕ) (f : PS2) (a b : ℕ) :
    mul2 (mono2 i j) f a b =
      if i ≤ a ∧ j ≤ b then f (a-i) (b-j) else 0 := by
  simp only [mul2, mono2, fs, ite_and, ite_mul, one_mul, zero_mul,
    sum_ite_irrel, sum_ite_eq', mem_range, Nat.lt_succ_iff]
  split_ifs <;> simp_all

lemma mono4_s (i j k l : ℕ) (h : i+j = k+l) : IsSegre (mono4 i j k l) := by
  intro a b c d hn
  simp only [mono4]
  split_ifs with hh
  · omega
  · rfl
lemma mono2_s (i j : ℕ) (h : (i+j)%2 = 0) : IsVeronese (mono2 i j) := by
  intro a b hn
  simp only [mono2]
  split_ifs with hh
  · omega
  · rfl

lemma one4_mul (f : PS4) : mul4 one4 f = f := by
  funext a b c d
  change mul4 (mono4 0 0 0 0) f a b c d = _
  simp [mono4_mul]
lemma one4_s : IsSegre one4 := mono4_s 0 0 0 0 rfl
lemma one2_mul (f : PS2) : mul2 (mono2 0 0) f = f := by
  funext a b
  simp [mono2_mul]

lemma mono4_cancel (i j k l : ℕ) {f g : PS4}
    (h : mul4 (mono4 i j k l) f = mul4 (mono4 i j k l) g) : f = g := by
  funext a b c d
  have e := congrFun (congrFun (congrFun (congrFun h (a+i)) (b+j)) (c+k)) (d+l)
  simpa [mono4_mul] using e
lemma mono2_cancel (i j : ℕ) {f g : PS2}
    (h : mul2 (mono2 i j) f = mul2 (mono2 i j) g) : f = g := by
  funext a b
  have e := congrFun (congrFun h (a+i)) (b+j)
  simpa [mono2_mul] using e

lemma t_mul (f : PS4) (a b c d : ℕ) :
    mul4 tElem4 f a b c d =
      (if 1 ≤ a ∧ 1 ≤ d then f (a-1) b c (d-1) else 0) -
      (if 1 ≤ b ∧ 1 ≤ c then f a (b-1) (c-1) d else 0) := by
  have h : mul4 tElem4 f a b c d =
      mul4 (mono4 1 0 0 1) f a b c d - mul4 (mono4 0 1 1 0) f a b c d := by
    simp only [mul4, tElem4, mono4, fs, sub_mul, sum_sub_distrib]
  rw [h]
  simp [mono4_mul]

lemma segre_mul {f g : PS4} (hf : IsSegre f) (hg : IsSegre g) :
    IsSegre (mul4 f g) := by
  intro a b c d h
  simp only [mul4, fs]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro k hk
  apply sum_eq_zero
  intro l hl
  simp only [mem_range, Nat.lt_succ_iff] at hi hj hk hl
  by_cases hh : i+j = k+l
  · rw [hg _ _ _ _ (by omega), mul_zero]
  · rw [hf _ _ _ _ hh, zero_mul]

lemma t_s : IsSegre tElem4 := by
  intro a b c d h
  change mono4 1 0 0 1 a b c d - mono4 0 1 1 0 a b c d = 0
  rw [mono4_s 1 0 0 1 rfl _ _ _ _ h, mono4_s 0 1 1 0 rfl _ _ _ _ h, sub_zero]

lemma tpow_s (n : ℕ) : IsSegre (tPow4 n) := by
  induction n with
  | zero => exact one4_s
  | succ n ih => exact segre_mul t_s ih

lemma tpow_add (n m : ℕ) : tPow4 (n+m) = mul4 (tPow4 n) (tPow4 m) := by
  induction n with
  | zero => simp [tPow4, one4_mul]
  | succ n ih => rw [Nat.succ_add, tPow4, ih, ← assoc4]; rfl

lemma t_cancelJ {f : PS4} (h : ∀ a b c d, c < 2 → mul4 tElem4 f a b c d = 0) :
    ∀ a b c d, c < 2 → f a b c d = 0 := by
  have h0 : ∀ a b d, f a b 0 d = 0 := by
    intro a b d
    have e := h (a+1) b 0 (d+1) (by omega)
    simpa [t_mul] using e
  intro a b c d hc
  have e := h (a+1) b c (d+1) hc
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  · exact h0 a b d
  · simpa [t_mul, h0] using e

lemma tpow_cancelJ (n : ℕ) {f : PS4}
    (h : ∀ a b c d, c < 2 → mul4 (tPow4 n) f a b c d = 0) :
    ∀ a b c d, c < 2 → f a b c d = 0 := by
  induction n with
  | zero => simpa [tPow4, one4_mul] using h
  | succ n ih =>
    apply ih
    apply t_cancelJ
    simpa [tPow4, assoc4] using h

lemma t_iffJ {f : PS4} (hf : IsSegre f) :
    InJ4 (mul4 tElem4 f) ↔ InJ4 f := by
  refine ⟨fun h => ⟨hf, t_cancelJ h.2⟩, fun h => ⟨segre_mul t_s hf, ?_⟩⟩
  intro a b c d hc
  rw [t_mul, h.2 _ _ _ _ hc, h.2 _ _ _ _ (by omega : c-1 < 2)]
  simp


lemma J_mul {a f : PS4} (ha : IsSegre a) (hf : InJ4 f) :
    InJ4 (mul4 a f) := by
  refine ⟨segre_mul ha hf.1, ?_⟩
  intro i j k l hk
  simp only [mul4, fs]
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  apply sum_eq_zero
  intro z hz
  apply sum_eq_zero
  intro w hw
  rw [hf.2 _ _ _ _ (by omega : k-z < 2), mul_zero]

def j4 := mono4 2 0 2 0
def k4 := mono4 2 0 0 2
lemma j4_J : InJ4 j4 := by
  refine ⟨mono4_s 2 0 2 0 rfl, ?_⟩
  intro a b c d hc
  simp only [j4, mono4]
  split_ifs <;> omega
lemma k4_s : IsSegre k4 := mono4_s 2 0 0 2 rfl

def twist4 (f : PS4) : PS4 := fun a b c d =>
  if 2 ≤ d then f a b (c+2) (d-2) else 0

lemma twist_s {f : PS4} (hf : InJ4 f) : IsSegre (twist4 f) := by
  intro a b c d hn
  simp only [twist4]
  split_ifs
  · exact hf.1 _ _ _ _ (by omega)
  · rfl

lemma twist_eq {f : PS4} (hf : InJ4 f) :
    mul4 j4 (twist4 f) = mul4 k4 f := by
  funext a b c d
  simp only [j4, k4, mono4_mul, twist4]
  split_ifs <;> try omega
  · congr 2; omega
  · exact (hf.2 _ _ _ _ (by omega)).symm

lemma twist_mul {a f : PS4} (ha : IsSegre a) (hf : InJ4 f) :
    twist4 (mul4 a f) = mul4 a (twist4 f) := by
  apply mono4_cancel 2 0 2 0
  change mul4 j4 _ = mul4 j4 _
  rw [twist_eq (J_mul ha hf), ← assoc4 j4, comm4 j4 a, assoc4, twist_eq hf,
    ← assoc4, comm4 k4 a, assoc4]

def idJ : SegreJDual where
  toFun f := f
  maps_segre _ hf := hf.1
  map_add _ _ _ _ := rfl
  map_smul _ _ _ _ := rfl

def twJ : SegreJDual where
  toFun := twist4
  maps_segre _ := twist_s
  map_add f g _ _ := by
    funext a b c d
    simp only [twist4, add4]
    split_ifs <;> simp
  map_smul _ _ := twist_mul

lemma dualRel (phi : SegreJDual) (f : PS4) (hf : InJ4 f) :
    mul4 j4 (phi.toFun f) = mul4 (phi.toFun j4) f := by
  rw [← phi.map_smul j4 f j4_J.1 hf, comm4 j4 f, phi.map_smul f j4 hf.1 j4_J,
    comm4 f]

lemma part1a : forall f1 f2 (hf1 : InJ4 f1) (hf2 : InJ4 f2),
    (forall phi, (evalJ f1 hf1).toFun phi = (evalJ f2 hf2).toFun phi) -> f1 = f2 := by
  intro f1 f2 hf1 hf2 h
  exact h idJ

lemma part1b : forall Psi : SegreJDoubleDual,
    exists f, exists hf : InJ4 f, forall phi, (evalJ f hf).toFun phi = Psi.toFun phi := by
  intro Psi
  let f := Psi.toFun idJ
  have h : mul4 j4 (Psi.toFun twJ) = mul4 k4 f :=
    Psi.map_smul_eq j4 k4 twJ idJ j4_J.1 k4_s (fun _ hf => twist_eq hf)
  have hf : InJ4 f := by
    refine ⟨Psi.maps_segre idJ, ?_⟩
    intro a b c d hc
    have e := congrFun (congrFun (congrFun (congrFun h (a+2)) b) c) (d+2)
    simpa [j4, k4, mono4_mul, show ¬ 2 ≤ c by omega] using e.symm
  refine ⟨f, hf, fun phi => ?_⟩
  apply mono4_cancel 2 0 2 0
  change mul4 j4 (phi.toFun f) = mul4 j4 (Psi.toFun phi)
  rw [dualRel phi f hf]
  exact (Psi.map_smul_eq j4 (phi.toFun j4) phi idJ j4_J.1
    (phi.maps_segre j4 j4_J) (dualRel phi)).symm

lemma enc4_one : enc4 one4 = 1 := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro b
  apply PowerSeries.ext
  intro c
  apply PowerSeries.ext
  intro d
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    by_cases hd : d = 0 <;> simp [enc4, enc2, one4, coeff_one, ha, hb, hc, hd]

lemma enc4_tpow (n : ℕ) : enc4 (tPow4 n) = enc4 tElem4 ^ n := by
  induction n with
  | zero => simp [tPow4, enc4_one]
  | succ n ih => rw [tPow4, enc4_mul, ih, pow_succ']

lemma enc4_t_ne : enc4 tElem4 ≠ 0 := by
  intro h
  have e := congrArg (fun x => coeff 1 (coeff 0 (coeff 0 (coeff 1 x)))) h
  norm_num [enc4, enc2, tElem4] at e

abbrev R4 := PowerSeries (PowerSeries (PowerSeries (PowerSeries ℤ)))
abbrev K4 := FractionRing R4
noncomputable def frac4 (f : PS4) : K4 := algebraMap R4 K4 (enc4 f)
lemma frac4_inj : Function.Injective frac4 :=
  (IsFractionRing.injective R4 K4).comp enc4_inj
lemma frac4_mul (a b : PS4) : frac4 (mul4 a b) = frac4 a * frac4 b := by
  simp [frac4, enc4_mul]
lemma frac4_tpow (n : ℕ) : frac4 (tPow4 n) = frac4 tElem4 ^ n := by
  simp [frac4, enc4_tpow]
lemma frac4_t_ne : frac4 tElem4 ≠ 0 := by
  exact (map_ne_zero_iff _ (IsFractionRing.injective R4 K4)).2 enc4_t_ne
lemma frac4_j_ne : frac4 j4 ≠ 0 := by
  apply (map_ne_zero_iff _ (IsFractionRing.injective R4 K4)).2
  intro h
  have e := congrArg (fun x => coeff 0 (coeff 2 (coeff 0 (coeff 2 x)))) h
  norm_num [enc4, enc2, j4, mono4] at e

noncomputable def locVal (p : PS4 × Nat) : K4 := frac4 p.1 / frac4 tElem4 ^ p.2

lemma loc_iff (p q : PS4 × Nat) : LocEquiv p q ↔ locVal p = locVal q := by
  unfold LocEquiv locVal
  rw [div_eq_div_iff (pow_ne_zero _ frac4_t_ne) (pow_ne_zero _ frac4_t_ne)]
  constructor
  · intro h
    have e := congrArg frac4 h
    simpa [frac4_mul, frac4_tpow, mul_comm] using e
  · intro h
    apply frac4_inj
    simpa [frac4_mul, frac4_tpow, mul_comm] using h

lemma loc_smul (a : PS4) (m : ℕ) (p : PS4 × Nat) :
    locVal (mul4 a p.1, m+p.2) = locVal (a,m) * locVal p := by
  simp only [locVal, frac4_mul, pow_add]
  rw [div_mul_div_comm]

lemma loc_zero (f : PS4) : locVal (f,0) = frac4 f := by simp [locVal]
lemma loc_smul0 (a : PS4) (p : PS4 × Nat) :
    locVal (mul4 a p.1,p.2) = frac4 a * locVal p := by
  simpa [loc_zero] using loc_smul a 0 p

def idK : LocJDual where
  toFun p := p
  maps_segre _ hp := hp.1
  respects_equiv _ _ _ _ h := h
  map_smul _ _ _ _ _ := rfl

def twK : LocJDual where
  toFun p := (twist4 p.1,p.2)
  maps_segre _ hp := twist_s hp
  respects_equiv p q hp hq h := by
    apply (loc_iff _ _).2
    have ep := congrArg frac4 (twist_eq hp)
    have eq := congrArg frac4 (twist_eq hq)
    simp only [frac4_mul] at ep eq
    have e := (loc_iff _ _).1 h
    unfold locVal at e ⊢
    simp only
    apply mul_left_cancel₀ frac4_j_ne
    rw [← mul_div_assoc, ← mul_div_assoc, ep, eq, mul_div_assoc, mul_div_assoc, e]
  map_smul a m p ha hp := by
    apply (loc_iff _ _).2
    rw [twist_mul ha hp]

lemma dualRelK (phi : LocJDual) (p : PS4 × Nat) (hp : InJK p) :
    frac4 j4 * locVal (phi.toFun p) = locVal (phi.toFun (j4,0)) * locVal p := by
  have h := (loc_iff _ _).1 (phi.map_smul j4 0 p j4_J.1 hp)
  have e := (loc_iff _ _).1 (phi.map_smul p.1 p.2 (j4,0) hp.1 j4_J)
  simp only [loc_smul, loc_zero] at h e
  rw [comm4 j4 p.1, Nat.zero_add, ← Nat.add_zero p.2] at h
  exact h.symm.trans (e.trans (mul_comm _ _))

lemma part2a : forall p1 p2 (hp1 : InJK p1) (hp2 : InJK p2),
    (forall phi, LocEquiv ((evalJK p1 hp1).toFun phi) ((evalJK p2 hp2).toFun phi)) ->
    LocEquiv p1 p2 := by
  intro p1 p2 hp1 hp2 h
  exact h idK

lemma psiK_J (Psi : LocJDoubleDual) : InJK (Psi.toFun idK) := by
  let p := Psi.toFun idK
  let q := Psi.toFun twK
  have h : LocEquiv (mul4 j4 q.1,q.2) (mul4 k4 p.1,p.2) := by
    simpa only [Nat.zero_add, p, q] using
      Psi.map_smul_eq j4 k4 0 0 twK idK j4_J.1 k4_s (by
        intro r hr
        simp only [Nat.zero_add]
        change LocEquiv (mul4 j4 (twist4 r.1),r.2) (mul4 k4 r.1,r.2)
        rw [twist_eq hr]
        rfl)
  refine ⟨Psi.maps_segre idK, tpow_cancelJ q.2 ?_⟩
  change mul4 (tPow4 p.2) (mul4 j4 q.1) = mul4 (tPow4 q.2) (mul4 k4 p.1) at h
  have e1 : mul4 (tPow4 p.2) (mul4 j4 q.1) = mul4 j4 (mul4 (tPow4 p.2) q.1) := by
    rw [← assoc4, comm4 (tPow4 p.2) j4, assoc4]
  have e2 : mul4 (tPow4 q.2) (mul4 k4 p.1) = mul4 k4 (mul4 (tPow4 q.2) p.1) := by
    rw [← assoc4, comm4 (tPow4 q.2) k4, assoc4]
  rw [e1,e2] at h
  intro a b c d hc
  have e := congrFun (congrFun (congrFun (congrFun h (a+2)) b) c) (d+2)
  simpa [j4, k4, mono4_mul, show ¬ 2 ≤ c by omega] using e.symm

lemma psiK_rel (Psi : LocJDoubleDual) (phi : LocJDual) :
    frac4 j4 * locVal (Psi.toFun phi) =
      locVal (phi.toFun (j4,0)) * locVal (Psi.toFun idK) := by
  let r := phi.toFun (j4,0)
  have h := Psi.map_smul_eq j4 r.1 0 r.2 phi idK j4_J.1
    (phi.maps_segre (j4,0) j4_J) (by
      intro s hs
      apply (loc_iff _ _).2
      rw [loc_smul, loc_smul, loc_zero]
      change frac4 j4 * locVal (phi.toFun s) = locVal (r.1,r.2) * locVal s
      rw [Prod.mk.eta]
      exact dualRelK phi s hs)
  have e := (loc_iff _ _).1 h
  rw [loc_smul, loc_smul, loc_zero, Prod.mk.eta] at e
  exact e

lemma part2b : forall Psi : LocJDoubleDual,
    exists p, exists hp : InJK p,
      forall phi, LocEquiv ((evalJK p hp).toFun phi) (Psi.toFun phi) := by
  intro Psi
  let p := Psi.toFun idK
  have hp : InJK p := psiK_J Psi
  refine ⟨p, hp, fun phi => ?_⟩
  apply (loc_iff _ _).2
  change locVal (phi.toFun p) = locVal (Psi.toFun phi)
  apply mul_left_cancel₀ frac4_j_ne
  rw [dualRelK phi p hp]
  exact (psiK_rel Psi phi).symm


lemma spec_t_pos (f : PS4) (p q : ℕ) :
    specMap (mul4 tElem4 f) (p+1) (q+1) = 0 := by
  simp only [specMap, fs, t_mul, sum_sub_distrib]
  change ℕ → ℕ → ℕ → ℕ → ℤ at f
  apply sub_eq_zero.mpr
  let S := ∑ a ∈ range (p+1), ∑ b ∈ range (q+1), f a b (p-a) (q-b)
  trans S
  · rw [sum_range_succ']
    simp
    apply sum_congr rfl
    intro a ha
    rw [sum_range_succ]
    simp
    apply sum_congr rfl
    intro b hb
    simp only [mem_range] at hb
    have hb' : 1 ≤ q+1-b := by omega
    have he : q+1-b-1 = q-b := by omega
    simp [hb', he]
  · symm
    rw [sum_range_succ]
    simp
    apply sum_congr rfl
    intro a ha
    rw [sum_range_succ']
    simp
    simp only [mem_range] at ha
    have ha' : 1 ≤ p+1-a := by omega
    have he : p+1-a-1 = p-a := by omega
    simp [ha', he]

lemma spec_t (f : PS4) (_ : IsSegre f) : specMap (mul4 tElem4 f) = fun _ _ => 0 := by
  funext p q
  cases p with
  | zero => simp [specMap, fs, t_mul]
  | succ p =>
    cases q with
    | zero => simp [specMap, fs, t_mul]
    | succ q => exact spec_t_pos f p q

lemma spec_zero_small {f : PS4} (hf : InJ4 f) (p q : ℕ) (hp : p < 2) :
    specMap f p q = 0 := by
  simp only [specMap, fs]
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  exact hf.2 _ _ _ _ (by omega)

lemma spec_zero_odd {f : PS4} (hf : InJ4 f) (p q : ℕ) (hp : (p+q)%2 = 1) :
    specMap f p q = 0 := by
  simp only [specMap, fs]
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  simp only [mem_range] at ha hb
  exact hf.1 _ _ _ _ (by omega)

lemma spec_zero_two {f : PS4} (hf : InJ4 f) : specMap f 2 0 = 0 := by
  simp only [specMap, fs]
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  simp only [mem_range] at ha hb
  by_cases h : 2-a < 2
  · exact hf.2 _ _ _ _ h
  · exact hf.1 _ _ _ _ (by omega)

lemma spec_into (f : PS4) (hf : InJ4 f) :
    exists g, InMax2 g ∧ specMap f = shiftU2 g := by
  let g : PS2 := fun p q => specMap f (p+2) q
  refine ⟨g, ⟨?_, spec_zero_two hf⟩, ?_⟩
  · intro p q hp
    exact spec_zero_odd hf _ _ (by omega)
  · funext p q
    by_cases hp : 2 ≤ p
    · simp [shiftU2, hp, g, Nat.sub_add_cancel hp]
    · simp [shiftU2, hp, spec_zero_small hf _ _ (by omega : p < 2)]

def liftSpec (g : PS2) : PS4 := fun a b c d =>
  if a+b = c+d ∧ 2 ≤ c ∧ (a = 0 ∨ d = 0) then g (a+c-2) (b+d) else 0

lemma liftSpec_J (g : PS2) : InJ4 (liftSpec g) := by
  constructor
  · intro a b c d h
    simp [liftSpec,h]
  · intro a b c d h
    simp [liftSpec, show ¬ 2 ≤ c by omega]

lemma liftSpec_eval (g : PS2) (hg : InMax2 g) (p q : ℕ) :
    specMap (liftSpec g) p q = shiftU2 g p q := by
  by_cases hp : 2 ≤ p
  · simp only [shiftU2, if_pos hp]
    by_cases hz : g (p-2) q = 0
    · simp only [specMap, fs, hz]
      apply sum_eq_zero
      intro a ha
      apply sum_eq_zero
      intro b hb
      simp only [mem_range] at ha hb
      have e1 : a+(p-a)-2 = p-2 := by omega
      have e2 : b+(q-b) = q := by omega
      simp [liftSpec, e1, e2, hz]
    · have hpar : (p+q)%2 = 0 := by
        by_contra h
        exact hz (hg.1 _ _ (by omega))
      have hdeg : 4 ≤ p+q := by
        by_contra h
        have e : p-2 = 0 ∧ q = 0 := by omega
        exact hz (by rw [e.1,e.2,hg.2])
      let n := (p+q)/2
      let a0 := p - min p n
      let b0 := n - a0
      have ha0 : a0 ≤ p := by omega
      have hb0 : b0 ≤ q := by
        dsimp [a0,b0,n]
        omega
      have hbal : a0+b0 = (p-a0)+(q-b0) := by
        dsimp [a0,b0,n]
        omega
      have hc0 : 2 ≤ p-a0 := by
        dsimp [a0,n]
        omega
      have hsel : a0 = 0 ∨ q-b0 = 0 := by
        dsimp [a0,b0,n]
        omega
      have hunique (a b : ℕ) (ha : a ≤ p) (hb : b ≤ q)
          (h : a+b = (p-a)+(q-b) ∧ 2 ≤ p-a ∧ (a = 0 ∨ q-b = 0)) :
          a = a0 ∧ b = b0 := by
        dsimp [a0,b0,n]
        omega
      simp only [specMap, fs]
      rw [sum_eq_single a0]
      · rw [sum_eq_single b0]
        · simp [liftSpec, hbal, hc0, hsel,
            show a0+(p-a0)-2 = p-2 by omega,
            show b0+(q-b0) = q by omega]
        · intro b hb hn
          simp only [mem_range] at hb
          have h : ¬ (a0+b = p-a0+(q-b) ∧ 2 ≤ p-a0 ∧ (a0 = 0 ∨ q-b = 0)) := by
            intro h
            exact hn (hunique a0 b ha0 (by omega) h).2
          simp [liftSpec,h]
        · intro h
          exact (h (mem_range.mpr (by omega))).elim
      · intro a ha hn
        simp only [mem_range] at ha
        apply sum_eq_zero
        intro b hb
        simp only [mem_range] at hb
        have h : ¬ (a+b = p-a+(q-b) ∧ 2 ≤ p-a ∧ (a = 0 ∨ q-b = 0)) := by
          intro h
          exact hn (hunique a b (by omega) (by omega) h).1
        simp [liftSpec,h]
      · intro h
        exact (h (mem_range.mpr (by omega))).elim
  · simp [shiftU2, hp, spec_zero_small (liftSpec_J g) p q (by omega : p < 2)]

lemma spec_onto (g : PS2) (hg : InMax2 g) :
    exists f, InJ4 f ∧ specMap f = shiftU2 g := by
  exact ⟨liftSpec g, liftSpec_J g, funext fun p => funext fun q => liftSpec_eval g hg p q⟩

def u2 := mono2 2 0
def v2 := mono2 0 2

lemma u2_M : InMax2 u2 := ⟨mono2_s 2 0 rfl, by decide⟩
lemma v2_M : InMax2 v2 := ⟨mono2_s 0 2 rfl, by decide⟩

def idM : MaxDual where
  toFun g := g
  maps_veronese _ hg := hg.1
  map_add _ _ _ _ := rfl
  map_smul _ _ _ _ := rfl

lemma maxRel (phi : MaxDual) :
    mul2 v2 (phi.toFun u2) = mul2 u2 (phi.toFun v2) := by
  rw [← phi.map_smul v2 u2 v2_M.1 u2_M, comm2 v2 u2,
    phi.map_smul u2 v2 u2_M.1 v2_M]

lemma maxVan (phi : MaxDual) (a b : ℕ) (ha : a < 2) : phi.toFun u2 a b = 0 := by
  have e := congrFun (congrFun (maxRel phi) a) (b+2)
  simpa [u2, v2, mono2_mul, show ¬ 2 ≤ a by omega] using e

def extM (phi : MaxDual) : PS2 := fun a b => phi.toFun u2 (a+2) b

lemma extM_eq (phi : MaxDual) : mul2 u2 (extM phi) = phi.toFun u2 := by
  funext a b
  by_cases ha : 2 ≤ a
  · simp [u2, mono2_mul, ha, extM, Nat.sub_add_cancel ha]
  · simp only [u2, mono2_mul, ha, false_and, if_false]
    exact (maxVan phi a b (by omega)).symm

def badM : MaxDoubleDual where
  toFun := extM
  maps_veronese phi := by
    intro p q hp
    exact phi.maps_veronese u2 u2_M _ _ (by omega)
  map_smul_eq a b phi1 phi2 _ _ h := by
    have e := h u2 u2_M
    rw [← extM_eq phi1, ← extM_eq phi2] at e
    apply mono2_cancel 2 0
    change mul2 u2 (mul2 a (extM phi1)) = mul2 u2 (mul2 b (extM phi2))
    calc
      _ = mul2 a (mul2 u2 (extM phi1)) := by rw [← assoc2, comm2 u2 a, assoc2]
      _ = mul2 b (mul2 u2 (extM phi2)) := e
      _ = _ := by rw [← assoc2, comm2 b u2, assoc2]

lemma part4 : exists Psi : MaxDoubleDual,
    forall g (hg : InMax2 g), ¬ (forall phi, (evalMax g hg).toFun phi = Psi.toFun phi) := by
  refine ⟨badM, fun g hg h => ?_⟩
  have e := congrFun (congrFun (h idM) 0) 0
  change g 0 0 = 1 at e
  rw [hg.2] at e
  omega

end OMA.Aux_mo_364828

open OMA.S_mo_364828 OMA.Aux_mo_364828 in
theorem OMA.solution : type_of% @OMA.S_mo_364828.main := by
  exact ⟨⟨part1a, part1b⟩, ⟨part2a, part2b⟩,
    ⟨spec_t, fun _ hf => t_iffJ hf, spec_into, spec_onto⟩, part4⟩
