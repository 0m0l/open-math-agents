import OMAStatements.S_mo_115013
import Mathlib

open OMA.S_mo_115013
open scoped BigOperators
namespace OMA.P_mo_115013

lemma sum_eq {n : Nat} (f : Fin n → Int) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma dot_add {n} (a b u : Fin n → Int) :
    dotInt (fun i => a i + b i) u = dotInt a u + dotInt b u := by
  simp [dotInt, sum_eq, add_mul, Finset.sum_add_distrib]

lemma dot_neg {n} (a u : Fin n → Int) :
    dotInt (fun i => -a i) u = -dotInt a u := by simp [dotInt, sum_eq]
lemma dot_neg_right {n} (a u : Fin n → Int) :
    dotInt a (fun i => -u i) = -dotInt a u := by simp [dotInt, sum_eq]
lemma dot_scale {n} (a u : Fin n → Int) (t : Int) :
    dotInt a (fun i => t * u i) = t * dotInt a u := by
  simp only [dotInt, sum_eq, Finset.mul_sum]; congr 1; funext i; ring

variable {r : Nat} (F : SmoothFan r) (c : Fin F.numCones)
def expand (x : Fin r → Int) : Fin r → Int := fun k => ∑ i, F.dualBasis c i k * x i
def coord (m : Fin r → Int) : Fin r → Int := fun i => dotInt m (F.ray (F.coneRays c i))

lemma coord_expand (x : Fin r → Int) : coord F c (expand F c x) = x := by
  funext j
  simp only [coord, expand, dotInt, sum_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  trans ∑ i, (∑ k, F.dualBasis c i k * F.ray (F.coneRays c j) k) * x i
  · simp only [Finset.sum_mul]; congr 1; funext i; congr 1; funext k; ring
  · have h i := F.unimodular c i j
    simp only [dotInt, sum_eq] at h
    simp [h, apply_ite (fun a : Int => a * _)]

lemma expand_coord (m : Fin r → Int) : expand F c (coord F c m) = m := by
  funext k
  simp only [coord, expand, dotInt, sum_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ l, (∑ i, F.dualBasis c i k * F.ray (F.coneRays c i) l) * m l
  · simp only [Finset.sum_mul]; congr 1; funext l; congr 1; funext i; ring
  · have h l := F.unimodular_dual c k l
    simp only [sum_eq] at h
    simp [h, apply_ite (fun a : Int => a * _), eq_comm]

def liftChart (x : LogForms r) : LogForms r := fun k α => expand F c (fun i => x i α) k
def readChart (η : LogForms r) : LogForms r := fun i α => coord F c (fun k => η k α) i

lemma read_lift (x) : readChart F c (liftChart F c x) = x := by
  funext i α; exact congrFun (coord_expand F c (fun j => x j α)) i
lemma lift_read (η) : liftChart F c (readChart F c η) = η := by
  funext k α; exact congrFun (expand_coord F c (fun j => η j α)) k
lemma reg_eq (ω) : regToLog F c ω = liftChart F c (fun i => mulZ i (ω i)) := by
  funext k α; simp [regToLog, liftChart, expand, sum_eq]

def incAt (i : Fin r) (α : MultiIdx r) : MultiIdx r :=
  fun j => if j = i then α j + 1 else α j

lemma dec_inc (i : Fin r) (α : MultiIdx r) : decAt i (incAt i α) = α := by
  funext j; by_cases h : j = i <;> simp [incAt, decAt, h]
lemma inc_dec (i : Fin r) (α : MultiIdx r) (h : α i ≠ 0) : incAt i (decAt i α) = α := by
  funext j; by_cases hj : j = i <;> simp [incAt, decAt, hj]
  omega

lemma recover (x : LogForms r) (h : ∀ i α, α i = 0 → x i α = 0) :
    (fun i => mulZ i (fun α => x i (incAt i α))) = x := by
  funext i α; by_cases hz : α i = 0
  · simp [mulZ, hz, h i α hz]
  · simp [mulZ, hz, inc_dec i α hz]

lemma reg_inj (ω₁ ω₂) (h : regToLog F c ω₁ = regToLog F c ω₂) : ω₁ = ω₂ := by
  simp only [reg_eq] at h
  have he := congrArg (readChart F c) h
  simp only [read_lift] at he
  funext i α
  simpa [mulZ, incAt, dec_inc, show incAt i α i ≠ 0 by simp [incAt]] using
    congrFun (congrFun he i) (incAt i α)

lemma pair_eq (η : LogForms r) (i : Fin r) (α : MultiIdx r) :
    pairLog η (F.ray (F.coneRays c i)) α = readChart F c η i α := rfl

lemma reg_kernel (η : LogForms r) (h : ∀ i α, α i = 0 → readChart F c η i α = 0) :
    ∃ ω, regToLog F c ω = η := by
  refine ⟨fun i α => readChart F c η i (incAt i α), ?_⟩
  rw [reg_eq, recover _ h, lift_read]

lemma res_zero (ω : RegForms r) (i : Fin r) : (resMap F c (regToLog F c ω) i).1 = fun _ => 0 := by
  funext α
  change (if α i = 0 then pairLog (regToLog F c ω) (F.ray (F.coneRays c i)) α else 0) = 0
  simp only [pair_eq, reg_eq, read_lift, mulZ]; split <;> simp_all

def norm (D : Fin F.numRays → Int) : Fin F.numRays → Int :=
  fun ρ => D ρ - divMap F (expand F c (fun i => D (F.coneRays c i))) ρ
lemma norm_cone (D) (i : Fin r) : norm F c D (F.coneRays c i) = 0 := by
  change _ - coord F c (expand F c _) i = 0
  rw [coord_expand, sub_self]

lemma norm_eq (D E) (h : LinEquiv F D E) : norm F c D = norm F c E := by
  obtain ⟨m, hm⟩ := h
  have he (ρ) : E ρ = D ρ + divMap F m ρ := by have := hm ρ; omega
  have hx : expand F c (fun i => E (F.coneRays c i)) =
      fun k => expand F c (fun i => D (F.coneRays c i)) k + m k := by
    funext k
    have hk := congrFun (expand_coord F c m) k
    simp only [expand, coord] at hk ⊢
    simp only [he, divMap, mul_add, Finset.sum_add_distrib, hk]
  funext ρ
  unfold norm
  rw [hx]
  have hh := he ρ
  unfold divMap at hh ⊢
  rw [dot_add]
  omega

def repr : PicGroup F → (Fin F.numRays → Int) := Quot.lift (norm F c) (norm_eq F c)
lemma proj_norm (D) : picProj F (norm F c D) = picProj F D := by
  symm; apply Quot.sound
  refine ⟨fun k => -expand F c (fun i => D (F.coneRays c i)) k, fun ρ => ?_⟩
  simp [norm, divMap, dot_neg]
lemma proj_repr (p : PicGroup F) : picProj F (repr F c p) = p :=
  Quot.inductionOn p (proj_norm F c)
lemma repr_cone (p : PicGroup F) (i : Fin r) : repr F c p (F.coneRays c i) = 0 :=
  Quot.inductionOn p (fun D => norm_cone F c D i)
lemma norm_fixed (D) (h : ∀ i, D (F.coneRays c i) = 0) : norm F c D = D := by
  funext ρ; simp [norm, expand, h, divMap, dotInt, sum_eq]
lemma pic_kernel (c : Fin F.numCones) (D) : picProj F D = picZero F ↔ ∃ m, D = divMap F m := by
  constructor
  · intro h
    have hn := congrArg (repr F c) h
    change norm F c D = norm F c (fun _ => 0) at hn
    have hz := norm_fixed F c (fun _ => 0) (fun _ => rfl)
    rw [hz] at hn
    refine ⟨expand F c (fun i => D (F.coneRays c i)), funext fun ρ => ?_⟩
    have hh := congrFun hn ρ
    change D ρ - _ = 0 at hh
    omega
  · rintro ⟨m, rfl⟩
    symm; apply Quot.sound
    exact ⟨m, fun ρ => sub_zero _⟩

lemma div_inj (c : Fin F.numCones) (m n) (h : divMap F m = divMap F n) : m = n := by
  have he : coord F c m = coord F c n := funext fun i => congrFun h (F.coneRays c i)
  simpa only [expand_coord] using congrArg (expand F c) he

lemma euler_chart :
    (∀ ω₁ ω₂, eulerIncl F c ω₁ = eulerIncl F c ω₂ → ω₁ = ω₂) ∧
    (∀ ω α, eulerProj F c (eulerIncl F c ω) α = picZero F) ∧
    (∀ s, (∀ α, eulerProj F c s α = picZero F) ↔ ∃ ω, eulerIncl F c ω = s) ∧
    (∀ P : MultiIdx r → PicGroup F, ∃ s, eulerProj F c s = P) := by
  have ok (ω : RegForms r) (α : MultiIdx r) :
      eulerProj F c (eulerIncl F c ω) α = picZero F :=
    (pic_kernel F c _).2 ⟨fun k => regToLog F c ω k α, rfl⟩
  refine ⟨?_, ok, ?_, fun P => ⟨⟨fun ρ α => repr F c (P α) ρ, fun i α _ => repr_cone F c _ i⟩,
    funext fun α => proj_repr F c _⟩⟩
  · intro ω₁ ω₂ h
    apply reg_inj F c
    apply funext; intro k; apply funext; intro α
    exact congrFun (div_inj F c _ _ (congrArg (fun s : EulerMiddle F c => fun ρ => s.1 ρ α) h)) k
  · intro s
    constructor
    · intro h
      choose m hm using fun α => (pic_kernel F c _).1 (h α)
      obtain ⟨ω, hω⟩ := reg_kernel F c (fun k α => m α k) (fun i α hz => by
        change divMap F (m α) (F.coneRays c i) = 0
        rw [← congrFun (hm α)]; exact s.2 i α hz)
      refine ⟨ω, Subtype.ext (funext fun ρ => funext fun α => ?_)⟩
      change pairLog (regToLog F c ω) (F.ray ρ) α = _
      rw [hω]; exact (congrFun (hm α) ρ).symm
    · rintro ⟨ω, rfl⟩
      exact ok ω

lemma degree (hs : IsCentrallySymmetric F) (D) (hD : LinEquiv F (canonicalDiv F) D) :
    totalDivDeg F D = -(F.numRays : Int) := by
  obtain ⟨opp, ho, hr⟩ := hs
  obtain ⟨m, hm⟩ := hD
  have hp ρ : divMap F m (opp ρ) = -divMap F m ρ := by
    change dotInt m (F.ray (opp ρ)) = _
    rw [show F.ray (opp ρ) = fun k => -F.ray ρ k from funext (hr ρ), dot_neg_right]; rfl
  have he := (Function.Involutive.bijective ho).sum_comp (divMap F m)
  change (∑ ρ, divMap F m (opp ρ)) = _ at he
  simp only [hp, Finset.sum_neg_distrib] at he
  have hz : (∑ ρ, divMap F m ρ) = 0 := by omega
  have hd ρ : D ρ = -1 + divMap F m ρ := by
    have h := hm ρ
    change D ρ - (-1) = _ at h
    omega
  simp [totalDivDeg, sum_eq, hd, Finset.sum_add_distrib, hz]

def unit (i : Fin r) : Fin r → Int := fun k => if k = i then 1 else 0
lemma dot_unit (u : Fin r → Int) (i : Fin r) : dotInt (unit i) u = u i := by
  simp [dotInt, sum_eq, unit, apply_ite (fun a : Int => a * _)]
lemma dot_comm (m u : Fin r → Int) : dotInt m u = dotInt u m := by
  simp only [dotInt, mul_comm]

lemma zero_left (u : Fin r → Int) : dotInt (fun _ => 0) u = 0 := by simp [dotInt, sum_eq]
lemma span_ray (ρ : Fin F.numRays) (v : Fin r → Int)
    (h : ∀ m, dotInt m (F.ray ρ) = 0 → dotInt m v = 0) :
    ∃ t : Int, v = fun k => t * F.ray ρ k := by
  obtain ⟨b, i, hi⟩ := F.ray_in_cone ρ
  let d := F.dualBasis b i
  have hd : dotInt d (F.ray ρ) = 1 := by
    rw [← hi]; simpa [d] using F.unimodular b i i
  refine ⟨dotInt d v, funext fun k => ?_⟩
  have hh := h (fun l => unit k l + -(F.ray ρ k * d l)) (by
    rw [dot_add, dot_unit, dot_neg, dot_comm _ (F.ray ρ), dot_scale, dot_comm, hd]; ring)
  rw [dot_add, dot_unit, dot_neg, dot_comm _ v, dot_scale, dot_comm v d] at hh
  linarith

lemma cot_dual (ρ : Fin F.numRays) (j : Int) (m : Fin r → Int) :
    klyachkoCotang F ρ j m ↔ ∀ v, klyachkoTang F ρ (1 - j) v → dotInt m v = 0 := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · simp [klyachkoCotang, klyachkoTang, show j ≤ -1 by omega,
      show ¬ 1 - j ≤ 0 by omega, show 1 - j ≠ 1 by omega, dot_comm m, zero_left]
  · simp only [klyachkoCotang, klyachkoTang]; norm_num
    constructor
    · intro hm t; simp [dot_scale, hm]
    · intro h; simpa using h 1
  · simp only [klyachkoCotang, if_neg (show ¬ j ≤ -1 by omega), if_neg (ne_of_gt h),
      klyachkoTang, if_pos (show 1 - j ≤ 0 by omega), true_implies]
    constructor
    · rintro rfl v; exact zero_left v
    · intro hz; exact funext fun k => by simpa [dot_comm m, dot_unit] using hz (unit k)

lemma tang_dual (ρ : Fin F.numRays) (j : Int) (v : Fin r → Int) :
    klyachkoTang F ρ j v ↔ ∀ m, klyachkoCotang F ρ (1 - j) m → dotInt m v = 0 := by
  rcases lt_trichotomy j 1 with h | rfl | h
  · simp [klyachkoTang, klyachkoCotang, show j ≤ 0 by omega,
      show ¬ 1 - j ≤ -1 by omega, show 1 - j ≠ 0 by omega, zero_left]
  · simp only [klyachkoTang, klyachkoCotang]; norm_num
    exact ⟨by rintro ⟨t, rfl⟩ m hm; simp [dot_scale, hm], span_ray F ρ v⟩
  · simp only [klyachkoTang, klyachkoCotang, if_neg (show ¬ j ≤ 0 by omega),
      if_neg (ne_of_gt h), if_pos (show 1 - j ≤ -1 by omega), true_implies]
    constructor
    · rintro rfl m; rw [dot_comm, zero_left]
    · intro hz; exact funext fun k => by simpa [dot_unit] using hz (unit k)

lemma mono (ρ : Fin F.numRays) (j₁ j₂ : Int) (m : Fin r → Int) (h : j₁ ≤ j₂)
    (hm : klyachkoCotang F ρ j₂ m) : klyachkoCotang F ρ j₁ m := by
  unfold klyachkoCotang at *
  split_ifs at hm ⊢ <;> first | trivial | omega | exact hm | simp [hm, zero_left]

lemma splitting (i : Fin r) (j : Int) (m : Fin r → Int) :
    klyachkoCotang F (F.coneRays c i) j m ↔
      ∀ i' : Fin r, (j ≥ 1 → coord F c m i' = 0) ∧ (j = 0 → i' = i → coord F c m i' = 0) := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · simp [klyachkoCotang, show j ≤ -1 by omega, show ¬ j ≥ 1 by omega, ne_of_lt h]
  · simp only [klyachkoCotang]; norm_num
    rfl
  · simp [klyachkoCotang, show ¬ j ≤ -1 by omega, ne_of_gt h, show j ≥ 1 by omega]
    exact ⟨fun h k => by simp [h, coord, zero_left], fun h => by
      rw [← expand_coord F c m, show coord F c m = fun _ => 0 from funext h]
      funext k; simp [expand]⟩

lemma global_zero (m v : Fin r → Int) (h : klyachkoGlobalCotang F m v) : v = fun _ => 0 := by
  by_cases hm : m = fun _ => 0
  · apply F.complete
    intro ρ
    have hρ := h ρ
    rw [hm] at hρ
    simp [zero_left, klyachkoCotang] at hρ
    exact hρ.le
  · have hn : (fun k => -m k) ≠ fun _ => 0 := by
      intro he; apply hm; funext k; have hh := congrFun he k; change -m k = 0 at hh; omega
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ¬ dotInt (fun k => -m k) (F.ray ρ) ≤ 0 := by
      by_contra! hh; exact hn (F.complete _ hh)
    rw [dot_neg] at hρ
    simpa [klyachkoCotang, show ¬ -dotInt m (F.ray ρ) ≤ -1 by omega,
      show -dotInt m (F.ray ρ) ≠ 0 by omega] using h ρ

lemma equivariance {n} (W : WeylFan n) (w : Fin W.weylOrder) (ρ : Fin W.fan.numRays)
    (j : Int) (m : Fin n → Int) :
    klyachkoCotang W.fan (W.actRay w ρ) j (W.actM w m) ↔ klyachkoCotang W.fan ρ j m := by
  by_cases h₁ : j ≤ -1
  · simp [klyachkoCotang, h₁]
  by_cases h₂ : j = 0
  · simp [klyachkoCotang, h₁, h₂, ← W.ray_equiv, W.pairing_inv]
  simp only [klyachkoCotang, if_neg h₁, if_neg h₂]
  exact ⟨fun h => W.actM_inj w _ _ (h.trans (W.actM_zero w).symm),
    fun h => h.symm ▸ W.actM_zero w⟩

lemma symA1 : IsCentrallySymmetric weylFanA1.fan := by
  let opp (i : Fin 2) : Fin 2 := ⟨1 - i.val, by omega⟩
  have ho : ∀ i : Fin 2, opp (opp i) = i := by decide +kernel
  have hr : ∀ (i : Fin 2) (k : Fin 1),
      weylFanA1.fan.ray (opp i) k = -weylFanA1.fan.ray i k := by decide +kernel
  exact ⟨opp, ho, hr⟩

abbrev fanA2 : SmoothFan 2 where
  numRays := 6
  ray := rayA2
  numCones := 6
  hasCone := by decide
  coneRays := coneRaysA2
  dualBasis := dualBasisA2
  unimodular := by decide +kernel
  unimodular_dual := by decide +kernel
  coneRays_inj := by decide +kernel
  ray_in_cone := fun ρ => ⟨ρ, 0, rfl⟩
  complete := by
    intro m h
    have h₀ := h 0
    have h₁ := h 1
    have h₃ := h 3
    have h₄ := h 4
    simp [dotInt, sumFin, rayA2] at h₀ h₁ h₃ h₄
    funext i; fin_cases i <;> dsimp at * <;> omega

set_option maxHeartbeats 1000000 in
def weylA2 : WeylFan 2 where
  fan := fanA2
  weylOrder := 6
  actN := actNA2
  actM := actMA2
  actRay := actRayA2
  actM_zero := by decide +kernel
  actM_inj := by
    intro w a b h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    funext i
    fin_cases w <;> fin_cases i <;> simp [actMA2] at h₀ h₁ ⊢ <;> omega
  pairing_inv := by
    intro w m u
    fin_cases w <;> simp [dotInt, sumFin, actNA2, actMA2] <;> ring
  ray_equiv := by decide +kernel

lemma symA2 : IsCentrallySymmetric fanA2 :=
  ⟨fun i => i + 3, by decide +kernel, by decide +kernel⟩

lemma picA1 :
    ∃ (deg : PicGroup weylFanA1.fan → Int) (inv : Int → PicGroup weylFanA1.fan),
      (∀ p, inv (deg p) = p) ∧ (∀ d, deg (inv d) = d) := by
  let c : Fin weylFanA1.fan.numCones := (0 : Fin 2)
  let D (d : Int) : Fin weylFanA1.fan.numRays → Int :=
    fun i => if i.val = 0 then 0 else d
  refine ⟨fun p => repr weylFanA1.fan c p (1 : Fin 2), fun d => picProj weylFanA1.fan (D d), ?_, ?_⟩
  · intro p
    have h₀ : repr weylFanA1.fan c p (0 : Fin 2) = 0 := repr_cone weylFanA1.fan c p 0
    have he : D (repr weylFanA1.fan c p (1 : Fin 2)) = repr weylFanA1.fan c p := by
      funext i; change _ = repr weylFanA1.fan c p (i : Fin 2)
      fin_cases i <;> first | rfl | exact h₀.symm
    exact (congrArg (picProj weylFanA1.fan) he).trans (proj_repr weylFanA1.fan c p)
  · intro d
    exact congrFun (norm_fixed weylFanA1.fan c (D d) (fun _ => rfl)) (1 : Fin 2)

lemma picA2 :
    ∃ (toZ4 : PicGroup fanA2 → (Fin 4 → Int)) (ofZ4 : (Fin 4 → Int) → PicGroup fanA2),
      (∀ p, ofZ4 (toZ4 p) = p) ∧ (∀ v, toZ4 (ofZ4 v) = v) := by
  let shift (i : Fin 4) : Fin 6 := ⟨i.val + 2, by omega⟩
  let D (v : Fin 4 → Int) (i : Fin 6) : Int :=
    if h : 2 ≤ i.val then v ⟨i.val - 2, by omega⟩ else 0
  refine ⟨fun p i => repr fanA2 0 p (shift i), fun v => picProj fanA2 (D v), ?_, ?_⟩
  · intro p
    have h₀ : repr fanA2 0 p 0 = 0 := repr_cone fanA2 0 p 0
    have h₁ : repr fanA2 0 p 1 = 0 := repr_cone fanA2 0 p 1
    have he : D (fun i => repr fanA2 0 p (shift i)) = repr fanA2 0 p := by
      funext i; fin_cases i <;> simp_all [D, shift] <;> rfl
    exact (congrArg (picProj fanA2) he).trans (proj_repr fanA2 0 p)
  · intro v
    funext i
    change norm fanA2 0 (D v) (shift i) = v i
    rw [norm_fixed fanA2 0 _ (by intro j; fin_cases j <;> rfl)]
    fin_cases i <;> rfl

end OMA.P_mo_115013
open OMA.P_mo_115013

theorem OMA.solution : type_of% @OMA.S_mo_115013.main := by
  refine ⟨?_, ?_, ?_, equivariance, ⟨symA1, rfl, picA1⟩,
    ⟨weylA2, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, symA2, rfl, picA2⟩⟩
  · intro r F c
    refine ⟨reg_inj F c, res_zero F c, fun η => ⟨?_, ?_⟩, ?_⟩
    · intro h
      apply reg_kernel F c η
      intro i α hz
      have hα := congrFun (h i) α
      change modZ i (pairLog η (F.ray (F.coneRays c i))) α = 0 at hα
      simpa [modZ, hz, pair_eq] using hα
    · rintro ⟨ω, rfl⟩; exact res_zero F c ω
    · intro g
      refine ⟨liftChart F c (fun i => (g i).1), ?_⟩
      funext i; apply Subtype.ext; funext α
      change modZ i (pairLog (liftChart F c (fun j => (g j).1)) (F.ray (F.coneRays c i))) α = _
      unfold modZ
      rw [pair_eq, read_lift]
      by_cases h : α i = 0 <;> simp [modZ, h, (g i).2 α]
  · intro r F
    let c : Fin F.numCones := ⟨0, F.hasCone⟩
    exact ⟨div_inj F c, pic_kernel F c, euler_chart F, degree F⟩
  · intro r F
    exact ⟨mono F, splitting F, cot_dual F, tang_dual F, global_zero F⟩
