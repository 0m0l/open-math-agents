import OMAStatements.S_mo_282862
import Mathlib

-- Problem: mo-282862
-- Upstream: https://mathoverflow.net/questions/282862
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_282862
namespace OMA.Aux_mo_282862
variable {p : ℕ} (hp : IsPrimeInt p)

lemma nz (h : IsPrimeInt p) : (p : ℚ) ≠ 0 := by
  have := h.1
  exact_mod_cast (show p ≠ 0 by omega)

def v (h : IsPrimeInt p) : ZLocP p → ℚ :=
  Quot.lift (fun x => (x.1 : ℚ) / (p : ℚ)^x.2) (by
    intro x y e
    apply (div_eq_div_iff (pow_ne_zero _ (nz h)) (pow_ne_zero _ (nz h))).2
    unfold zlocEquiv at e
    exact_mod_cast e)

lemma inj (h : IsPrimeInt p) : Function.Injective (v h) := by
  intro x y
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  intro e
  apply Quot.sound
  unfold zlocEquiv
  have d := (div_eq_div_iff (pow_ne_zero x.2 (nz h)) (pow_ne_zero y.2 (nz h))).1
    (show (x.1 : ℚ) / (p : ℚ)^x.2 = (y.1 : ℚ) / (p : ℚ)^y.2 from e)
  exact_mod_cast d

lemma vm (a : ℤ) (k : ℕ) : v hp (mkZLoc p a k) = a / (p : ℚ)^k := rfl
lemma va (x y : ZLocP p) : v hp (zlocAdd p x y) = v hp x + v hp y := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  change ((↑(x.1 * (p : ℤ)^y.2 + y.1 * (p : ℤ)^x.2) : ℚ) / (p : ℚ)^(x.2+y.2)) =
    (x.1 : ℚ) / (p : ℚ)^x.2 + (y.1 : ℚ) / (p : ℚ)^y.2
  push_cast
  rw [pow_add, div_add_div _ _ (pow_ne_zero _ (nz hp)) (pow_ne_zero _ (nz hp))]
  ring

lemma vs (a : ℤ) (x : ZLocP p) :
    v hp (zlocMul p (intToZLoc p a) x) = a * v hp x := by
  induction x using Quot.ind with | _ x =>
  change (↑(a*x.1) : ℚ) / (p : ℚ)^(0+x.2) = a * ((x.1 : ℚ) / (p : ℚ)^x.2)
  simp [mul_div_assoc]

lemma vd (x y : ZLocP p) : v hp (zlocSub p x y) = v hp x - v hp y := by
  rw [zlocSub, va, sub_eq_add_neg]
  congr 1
  induction y using Quot.ind with | _ y =>
  change (↑(-y.1) : ℚ) / (p : ℚ)^y.2 = -((y.1 : ℚ) / (p : ℚ)^y.2)
  simp [neg_div]

def integral (x : ℚ) := ∃ a : ℤ, x = a

lemma zeroOrd (x : ZLocP p) : HasPOrderGe p 0 x ↔ integral (v hp x) := by
  change (∃ a : ℤ, x = mkZLoc p (a * (p : ℤ)^0) 0) ↔ _
  simp [← (inj hp).eq_iff, vm, integral]

lemma negOrd (x : ZLocP p) (k : ℕ) :
    HasPOrderGe p (-(k : ℤ)) x ↔ integral ((p : ℚ)^k * v hp x) := by
  cases k with
  | zero => simp [zeroOrd hp]
  | succ k =>
    change (∃ a : ℤ, x = mkZLoc p a (k+1)) ↔ _
    simp only [← (inj hp).eq_iff, vm, integral, eq_div_iff (pow_ne_zero _ (nz hp)),
      mul_comm (v hp x)]

lemma oneOrd (x : ZLocP p) :
    HasPOrderGe p 1 x ↔ ∃ a : ℤ, v hp x = a * (p : ℚ) := by
  change (∃ a : ℤ, x = mkZLoc p (a * (p : ℤ)^1) 0) ↔ _
  simp [← (inj hp).eq_iff, vm]

include hp in
lemma strip (w : ℤ) (hw : ¬ (p : ℤ) ∣ w) (k : ℕ) (a : ℤ)
    (e : (p : ℤ)^k ∣ w*a) : (p : ℤ)^k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at e
    obtain ⟨b,rfl⟩ := (hp.2 w a (dvd_trans (dvd_mul_right _ _) e)).resolve_left hw
    rw [mul_left_comm] at e
    have := hp.1
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih b ((mul_dvd_mul_iff_left
      (show (p : ℤ) ≠ 0 by omega)).mp e))

lemma divides (w a : ℤ) (k : ℕ) (x : ℚ) (ha : (p : ℚ)^k*x = a)
    (h : integral (w*x)) : (p : ℤ)^k ∣ w*a := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b, ?_⟩
  have e : (w : ℚ)*a = (p : ℚ)^k*b := by rw [← ha, ← hb]; ring
  exact_mod_cast e

lemma denom (x : ZLocP p) : ∃ k : ℕ, integral ((p : ℚ)^k * v hp x) := by
  induction x using Quot.ind with | _ x =>
  refine ⟨x.2, x.1, ?_⟩
  change (p : ℚ)^x.2 * ((x.1 : ℚ) / (p : ℚ)^x.2) = _
  field_simp [nz hp]

include hp in
lemma cancel (w : ℤ) (hw : ¬ (p : ℤ) ∣ w) (x : ℚ)
    (d : ∃ k : ℕ, integral ((p : ℚ)^k*x)) (e : integral (w*x)) : integral x := by
  obtain ⟨k,a,ha⟩ := d
  obtain ⟨b,rfl⟩ := strip hp w hw k a (divides w a k x ha e)
  push_cast at ha
  exact ⟨b, mul_left_cancel₀ (pow_ne_zero _ (nz hp)) ha⟩

variable {I : Type} {T : (I → ZLocP p) → I → ZLocP p}
  {F G : I → ZLocP p} {a b : ℤ}

include hp
lemma delta (ht : IsPIntegralOp p T) (hf : T F = smulSeries p a F)
    (hg : T G = smulSeries p b G) (hs : SeriesPOrderGe p 0 (addSeries p F G)) :
    deltaOp p T b (addSeries p F G) = smulSeries p (a-b) F ∧
    SeriesPOrderGe p 0 (deltaOp p T b (addSeries p F G)) := by
  constructor
  · unfold deltaOp
    rw [ht.1, hf, hg]
    funext n
    apply inj hp
    simp only [subSeries, addSeries, smulSeries, vd, va, vs, Int.cast_sub]
    ring
  · intro n
    obtain ⟨u,hu⟩ := (zeroOrd hp _).mp (ht.2.2 _ hs n)
    obtain ⟨t,ht'⟩ := (zeroOrd hp _).mp (hs n)
    apply (zeroOrd hp _).mpr
    refine ⟨u-b*t, ?_⟩
    simp only [deltaOp, subSeries, smulSeries, vd, vs, hu, ht', Int.cast_sub, Int.cast_mul]

lemma sharp (ht : IsPIntegralOp p T) (hf : T F = smulSeries p a F)
    (hg : T G = smulSeries p b G) (w : ℤ) (he : a-b = w*p)
    (hs : SeriesPOrderGe p 0 (addSeries p F G)) (hw : ¬ (p : ℤ) ∣ w) :
    SeriesPOrderGe p (-1) F ∧
    (SeriesPOrderGe p 1 (deltaOp p T b (addSeries p F G)) ↔ SeriesPOrderGe p 0 F) := by
  obtain ⟨ed,hd⟩ := delta hp ht hf hg hs
  rw [ed, he] at hd ⊢
  constructor
  · intro n
    apply (negOrd hp _ 1).mpr
    rw [pow_one]
    apply cancel hp w hw
    · obtain ⟨k,u,hu⟩ := denom hp (F n)
      exact ⟨k,p*u, by push_cast; rw [← hu]; ring⟩
    · have h := (zeroOrd hp _).mp (hd n)
      simpa only [smulSeries, vs, Int.cast_mul, Int.cast_natCast, mul_assoc] using h
  · constructor
    · intro h n
      obtain ⟨u,hu⟩ := (oneOrd hp _).mp (h n)
      simp only [smulSeries, vs, Int.cast_mul, Int.cast_natCast] at hu
      apply (zeroOrd hp _).mpr
      apply cancel hp w hw _ (denom hp _)
      refine ⟨u, mul_right_cancel₀ (nz hp) ?_⟩
      rw [← hu]
      ring
    · intro h n
      obtain ⟨u,hu⟩ := (zeroOrd hp _).mp (h n)
      apply (oneOrd hp _).mpr
      refine ⟨w*u, ?_⟩
      simp only [smulSeries, vs, hu, Int.cast_mul, Int.cast_natCast]
      ring

lemma higher (ht : IsPIntegralOp p T) (hf : T F = smulSeries p a F)
    (hg : T G = smulSeries p b G) (hs : SeriesPOrderGe p 0 (addSeries p F G))
    (k : ℕ) (ho : SeriesPOrderEq p (-((k+1 : ℕ) : ℤ)) F) :
    (p : ℤ)^(k+1) ∣ a-b := by
  obtain ⟨ed,hd⟩ := delta hp ht hf hg hs
  rw [ed] at hd
  by_contra hn
  apply ho.2
  rw [show -((k+1 : ℕ) : ℤ)+1 = -(k : ℤ) by omega]
  intro n
  obtain ⟨u,hu⟩ := (negOrd hp _ (k+1)).mp (ho.1 n)
  have h := (zeroOrd hp _).mp (hd n)
  rw [smulSeries, vs] at h
  have d := divides (a-b) u _ _ hu h
  rw [mul_comm] at d
  have du : (p : ℤ) ∣ u := by
    by_contra hnu
    exact hn (strip hp u hnu _ _ d)
  obtain ⟨t,rfl⟩ := du
  rw [pow_succ', mul_assoc, Int.cast_mul, Int.cast_natCast] at hu
  exact (negOrd hp _ k).mpr ⟨t, mul_left_cancel₀ (nz hp) hu⟩

abbrev S (p : ℕ) := SiegelIdx → ZLocP p

def op (p : ℕ) (b w : ℤ) (H : S p) : S p := fun n =>
  if n = 0 then smulSeries p b H 0 else
    zlocAdd p (smulSeries p (b+w*p) H n) (smulSeries p w H 0)

def f (p : ℕ) : S p := fun n => if n = 0 then mkZLoc p 0 0 else mkZLoc p 1 1
def g (p : ℕ) : S p := fun n => if n = 0 then mkZLoc p 1 0 else mkZLoc p (-1) 1

lemma good (b w : ℤ) : IsPIntegralOp p (op p b w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H K
    funext n
    apply inj hp
    by_cases h : n = 0 <;> simp [op, h, addSeries, smulSeries, va, vs] <;> ring
  · intro c H
    funext n
    apply inj hp
    by_cases h : n = 0 <;> simp [op, h, smulSeries, va, vs] <;> ring
  · intro H h n
    obtain ⟨u,hu⟩ := (zeroOrd hp _).mp (h n)
    obtain ⟨t,ht⟩ := (zeroOrd hp _).mp (h 0)
    apply (zeroOrd hp _).mpr
    by_cases e : n = 0
    · exact ⟨b*t, by simp [op, e, smulSeries, vs, ht]⟩
    · exact ⟨(b+w*p)*u+w*t, by simp [op, e, smulSeries, va, vs, hu, ht]⟩

lemma commuteOp (b w c z : ℤ) (H : S p) :
    op p b w (op p c z H) = op p c z (op p b w H) := by
  funext n
  apply inj hp
  by_cases h : n = 0 <;> simp [op, h, smulSeries, va, vs] <;> ring

lemma eigen (b w : ℤ) :
    op p b w (f p) = smulSeries p (b+w*p) (f p) ∧
    op p b w (g p) = smulSeries p b (g p) := by
  constructor
  · funext n
    apply inj hp
    by_cases h : n = 0 <;> simp [op, h, smulSeries, va, vs, f, vm]
  · funext n
    apply inj hp
    by_cases h : n = 0 <;> simp [op, h, smulSeries, va, vs, g, vm]
    field_simp [nz hp]
    ring

lemma sumInt : SeriesPOrderGe p 0 (addSeries p (f p) (g p)) := by
  intro n
  apply (zeroOrd hp _).mpr
  by_cases h : n = 0
  · exact ⟨1, by simp [addSeries, va, f, g, h, vm]⟩
  · exact ⟨0, by simp [addSeries, va, f, g, h, vm, neg_div]⟩

lemma bad : ¬ SeriesPOrderGe p 0 (f p) := by
  intro h
  obtain ⟨t,ht⟩ := (zeroOrd hp _).mp (h (1,0,0))
  have e : ((1,0,0) : SiegelIdx) ≠ 0 := by decide
  simp [f, e, vm] at ht
  have eq : (1 : ℚ) = t * (p : ℚ) := (div_eq_iff (nz hp)).mp (by simpa using ht)
  have he : (1 : ℤ) = t*p := by exact_mod_cast eq
  have := hp.1
  rcases le_or_gt t 0 with ht'|ht' <;> nlinarith

end OMA.Aux_mo_282862
open OMA.Aux_mo_282862

theorem OMA.solution : type_of% @OMA.S_mo_282862.main := by
  constructor
  · intro p hp
    refine ⟨?_, ?_, ?_⟩
    · intro I T F G a b w ht hf hg e hs
      obtain ⟨ed, hd⟩ := delta hp ht hf hg hs
      rw [e] at ed
      exact ⟨ed, hd, sharp hp ht hf hg w e hs⟩
    · intro I T F G a b k hk ht hf hg hs ho
      cases k with
      | zero => omega
      | succ k => exact higher hp ht hf hg hs k ho
    · intro J A B h _
      choose w hw using h
      have e (i : J) : A i = B i + w i * p := by
        rw [mul_comm (w i)]
        exact sub_eq_iff_eq_add'.mp (hw i)
      have eig (i : J) :
          op p (B i) (w i) (f p) = smulSeries p (A i) (f p) ∧
          op p (B i) (w i) (g p) = smulSeries p (B i) (g p) := by
        rw [e]
        exact eigen hp _ _
      refine ⟨fun i => op p (B i) (w i), f p, g p, fun i => good hp _ _,
        fun i j => commuteOp hp _ _ _ _, eig, sumInt hp, ⟨?_, bad hp⟩, ?_⟩
      · intro n
        change ∃ a : ℤ, f p n = mkZLoc p a 1
        by_cases hn : n = 0
        · exact ⟨0, inj hp (by simp [f, hn, vm])⟩
        · exact ⟨1, by simp [f, hn]⟩
      · intro i hi
        have hwi : ¬ (p : ℤ) ∣ w i := by
          intro d
          apply hi
          rw [hw, pow_two]
          exact mul_dvd_mul_left _ d
        have he : A i - B i = w i * p := (hw i).trans (mul_comm _ _)
        have ht := good hp (B i) (w i)
        exact ⟨(delta hp ht (eig i).1 (eig i).2 (sumInt hp)).2,
          fun h1 => bad hp ((sharp hp ht (eig i).1 (eig i).2 (w i) he
            (sumInt hp) hwi).2.mp h1)⟩
  · refine ⟨⟨by decide, ?_⟩, Unit, fun _ => 3, fun _ => 0, fun _ => by norm_num,
      ⟨(), by decide⟩⟩
    intro a b h
    exact (show Prime (3 : ℤ) by norm_num).dvd_or_dvd h
