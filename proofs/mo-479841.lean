import OMAStatements.S_mo_479841
import Mathlib

-- Problem: mo-479841
-- Upstream: https://mathoverflow.net/questions/479841
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_479841
open OMA.S_mo_479841
theorem geo :
    (∀ (K : Type) (R : FrobRing K),
      IsSL2Fixed R (sl2MatOne R) ∧
      (∀ g h, IsSL2Fixed R g → IsSL2Fixed R h → IsSL2Fixed R (sl2MatMul R g h)) ∧
      (∀ g, IsSL2Fixed R g → IsSL2Fixed R (sl2MatInv R g)) ∧
      (∀ g p, IsSL2Fixed R g → dlDet R (sl2Act R g p) = dlDet R p) ∧
      (IsCoxeterTorus R R.one ∧
       ∀ t₁ t₂, IsCoxeterTorus R t₁ → IsCoxeterTorus R t₂ → IsCoxeterTorus R (R.mul t₁ t₂)) ∧
      (∀ t p, IsCoxeterTorus R t → OnDrinfeldCurve R p → OnDrinfeldCurve R (torusAct R t p)) ∧
      (∀ g t p, sl2Act R g (torusAct R t p) = torusAct R t (sl2Act R g p)) ∧
      (∀ p q, OnDrinfeldCurve R p → OnDrinfeldCurve R q →
        (R.mul p.1 q.2 = R.mul p.2 q.1 ↔
          ∃ t, IsCoxeterTorus R t ∧ torusAct R t p = q ∧
            ∀ t', torusAct R t' p = q → t' = t))) := by
  intro K R
  let : Add K := ⟨R.add⟩
  let : Mul K := ⟨R.mul⟩
  let : Neg K := ⟨R.neg⟩
  let : Zero K := ⟨R.zero⟩
  let : One K := ⟨R.one⟩
  let : CommRing K := CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.neg_add_cancel
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib
  have ha (x y : K) : R.add x y = x + y := rfl
  have hm (x y : K) : R.mul x y = x * y := rfl
  have hn (x : K) : R.neg x = -x := rfl
  have hs (x y : K) : frobSub R x y = x - y := rfl
  have ho : R.one = 1 := rfl
  have hz : R.zero = 0 := rfl
  let f : K →+* K := ⟨⟨⟨R.F, R.F_one⟩, R.F_mul⟩, R.F_zero, R.F_add⟩
  have hf (x : K) : R.F x = f x := rfl
  simp only [IsSL2Fixed, sl2MatOne, sl2MatMul, sl2MatInv, OnDrinfeldCurve, dlDet,
    sl2Act, torusAct, IsCoxeterTorus, hs, ha, hm, hn, ho, hz, hf]
  refine ⟨by simp, ?_, ?_, ?_, ⟨by simp, ?_⟩, ?_, ?_, ?_⟩
  · rintro g h ⟨a,b,c,d,e⟩ ⟨i,j,k,l,m⟩
    simp only [map_add, map_mul, a,b,c,d,i,j,k,l, true_and]
    linear_combination (h.a*h.d-h.b*h.c) * e + m
  · rintro g ⟨a,b,c,d,e⟩
    simp only [map_neg,a,b,c,d,true_and]
    linear_combination e
  · rintro g p ⟨a,b,c,d,e⟩
    simp only [map_add,map_mul,a,b,c,d]
    linear_combination (f p.1*p.2-p.1*f p.2) * e
  · intro x y h k
    rw [map_mul]
    linear_combination (y*f y)*h + k
  · intro t p h k
    simp only [map_mul]
    linear_combination (f p.1*p.2-p.1*f p.2)*h + k
  · intro g t p
    ext <;> ring
  · rintro ⟨x,y⟩ ⟨u,v⟩
    dsimp
    intro h k
    let t := f x*v-u*f y
    have recover (s : K) (e : (s*x,s*y) = (u,v)) : s = t := by
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      unfold t
      linear_combination -s*h
    constructor
    · intro e
      have a : t*x = u := by
        unfold t
        linear_combination u*h + f x*e
      have b : t*y = v := by
        unfold t
        linear_combination v*h + f y*e
      refine ⟨t, ?_, Prod.ext a b, recover⟩
      rw [← a, ← b, map_mul, map_mul] at k
      linear_combination k - t*f t*h
    · rintro ⟨s,_,e,_⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      ring

lemma sums {n : ℕ} (f : Fin n → ℤ) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_castSucc, ih]; rfl

theorem perm :
    (∀ (q : Nat) (σ : Fin (q + 1) → Fin (q + 1)), IsBijection σ →
      (∀ f : Fin (q + 1) → Int, IsConst f → IsConst (fun i => f (σ i))) ∧
      (∀ f : Fin (q + 1) → Int, IsSteinberg f → IsSteinberg (fun i => f (σ i))) ∧
      (∀ f : Fin (q + 1) → Int, IsConst f → IsSteinberg f → ∀ i, f i = 0) ∧
      (∀ f : Fin (q + 1) → Int,
        ∃ f₁ fSt : Fin (q + 1) → Int,
          IsConst f₁ ∧ IsSteinberg fSt ∧
          (∀ i, ((q + 1 : Nat) : Int) * f i = f₁ i + fSt i) ∧
          (∀ g₁ gSt : Fin (q + 1) → Int,
            IsConst g₁ → IsSteinberg gSt →
            (∀ i, ((q + 1 : Nat) : Int) * f i = g₁ i + gSt i) →
            (∀ i, g₁ i = f₁ i) ∧ (∀ i, gSt i = fSt i)) ∧
          (∀ h₁ hSt : Fin (q + 1) → Int,
            IsConst h₁ → IsSteinberg hSt →
            (∀ i, ((q + 1 : Nat) : Int) * f (σ i) = h₁ i + hSt i) →
            (∀ i, h₁ i = f₁ (σ i)) ∧ (∀ i, hSt i = fSt (σ i))))) := by
  intro q σ hσ
  let e := Equiv.ofBijective σ ⟨fun {_ _} h => hσ.1 _ _ h,hσ.2⟩
  have perm (f : Fin (q+1) → ℤ) : ∑ i, f (σ i) = ∑ i, f i := Equiv.sum_comp e f
  simp only [IsSteinberg, sums]
  have constSum (f : Fin (q+1) → ℤ) (h : IsConst f) (i : Fin (q+1)) :
      ∑ j, f j = (↑(q+1 : ℕ) : ℤ) * f i := by
    calc
      _ = ∑ _j : Fin (q+1), f i := Finset.sum_congr rfl fun j _ => h j i
      _ = _ := by simp
  have hn : (↑(q+1 : ℕ) : ℤ) ≠ 0 := by positivity
  refine ⟨fun f h i j => h _ _, fun f h => (perm f).trans h, ?_, ?_⟩
  · intro f h k i
    exact (mul_eq_zero.mp ((constSum f h i).symm.trans k)).resolve_left hn
  · intro f
    refine ⟨fun _ => ∑ j, f j, fun i => ↑(q+1 : ℕ) * f i - ∑ j, f j,
      fun _ _ => rfl, ?_, fun i => by ring, ?_, ?_⟩
    · simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
    all_goals
      intro g s hg hs eq
      have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, hs, add_zero] at total
      try rw [perm] at total
      have he (i) := mul_left_cancel₀ hn (total.trans (constSum g hg i))
      exact ⟨fun i => (he i).symm, fun i => by dsimp only; rw [he i, eq i]; ring⟩

lemma leftSum {N n : ℕ} (G : FinGroup N) (a : Fin n → ℤ)
    (u : Fin n → Fin N → ℤ) (v : Fin N → ℤ) :
    innerZ G (fun g => sumFin fun i => a i * u i g) v =
    ∑ i, a i * innerZ G (u i) v := by
  simp only [innerZ, sums, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma rightSum {N n : ℕ} (G : FinGroup N) (a : Fin n → ℤ)
    (u : Fin n → Fin N → ℤ) (v : Fin N → ℤ) :
    innerZ G v (fun g => sumFin fun i => a i * u i g) =
    ∑ i, a i * innerZ G v (u i) := by
  simp only [innerZ, sums, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma squares {r : ℕ} (m : Fin r → ℕ) :
    (∑ i, (m i : ℤ) * m i) = 1 ↔ ∃ i, m i = 1 ∧ ∀ j, j ≠ i → m j = 0 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! hz
      simp [hz] at h
    let f (j : Fin r) := (m j : ℤ) * m j
    have e := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).trans h
    have pos : 1 ≤ f i := by
      have hp : (1 : ℤ) ≤ m i := by omega
      exact one_le_mul_of_one_le_of_one_le hp hp
    have nn (j) : 0 ≤ f j := mul_self_nonneg _
    have rest := Finset.sum_nonneg (s := Finset.univ.erase i) (fun j _ => nn j)
    have z : ∑ j ∈ Finset.univ.erase i, f j = 0 := by omega
    refine ⟨i, ?_, ?_⟩
    · have eq : f i = 1 := by omega
      unfold f at eq
      have : (m i : ℤ) = 1 := by nlinarith
      omega
    · intro j hj
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).mp z j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
      simpa [f] using he
  · rintro ⟨i,hi,h⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [hi]
    · intro j _ hj
      simp [h j hj]

theorem chars :
    (∀ (N D r : Nat) (G : FinGroup N) (irred : Fin r → Fin N → Int),
      0 < N → IsOrthonormal G irred →
      (∀ (mult : Fin (D + 1) → Fin r → Nat) (ρ : Fin r),
        innerZ G (lefschetzChar irred mult) (irred ρ) =
          (N : Int) * sumFin (fun i : Fin (D + 1) => altSign i.val * (mult i ρ : Int))) ∧
      (∀ (mult : Fin (D + 1) → Fin r → Nat),
        (∀ ρ i j, 0 < mult i ρ → 0 < mult j ρ → i = j) →
        (∀ ρ i, 0 < mult i ρ →
          innerZ G (lefschetzChar irred mult) (irred ρ) =
            altSign i.val * (N : Int) * (mult i ρ : Int) ∧
          innerZ G (lefschetzChar irred mult) (irred ρ) ≠ 0) ∧
        (∀ ρ, (∀ i, mult i ρ = 0) →
          innerZ G (lefschetzChar irred mult) (irred ρ) = 0)) ∧
      (∀ (mult : Fin (D + 1) → Fin r → Nat) (d : Fin (D + 1)),
        (∀ i, i ≠ d → ∀ ρ, mult i ρ = 0) →
        (∀ ρ, altSign d.val * innerZ G (lefschetzChar irred mult) (irred ρ) =
            (N : Int) * (mult d ρ : Int)) ∧
        innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) =
          (N : Int) * sumFin (fun ρ : Fin r => (mult d ρ : Int) * (mult d ρ : Int)) ∧
        (innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) = (N : Int) ↔
          ∃ ρ, mult d ρ = 1 ∧ ∀ ρ', ρ' ≠ ρ → mult d ρ' = 0)) ∧
      (1 ≤ D → 1 ≤ r →
        ∃ m₁ m₂ : Fin (D + 1) → Fin r → Nat,
          m₁ ≠ m₂ ∧ ∀ g, lefschetzChar irred m₁ g = lefschetzChar irred m₂ g)) := by
  intro N D r G u hN ho
  unfold IsOrthonormal at ho
  have hn : (N : ℤ) ≠ 0 := by positivity
  have extract (m : Fin (D+1) → Fin r → ℕ) (ρ : Fin r) :
      innerZ G (lefschetzChar u m) (u ρ) =
      (N : ℤ) * sumFin (fun i => altSign i.val * (m i ρ : ℤ)) := by
    unfold lefschetzChar
    rw [leftSum G (fun i : Fin (D+1) => altSign i.val) (degChar u m), sums, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold degChar
    rw [leftSum G (fun j => (m i j : ℤ)) u]
    simp [ho, mul_ite]
    ring
  have single (m : Fin (D+1) → Fin r → ℕ) (ρ : Fin r) (d : Fin (D+1))
      (h : ∀ i, i ≠ d → m i ρ = 0) :
      innerZ G (lefschetzChar u m) (u ρ) = altSign d.val * (N : ℤ) * m d ρ := by
    rw [extract, sums, Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
    · ring
    · intro i _ hi
      simp [h i hi]
  refine ⟨extract, ?_, ?_, ?_⟩
  · intro m dis
    constructor
    · intro ρ i hi
      have eq := single m ρ i fun j hj => Nat.eq_zero_of_not_pos fun p => hj (dis ρ j i p hi)
      refine ⟨eq, ?_⟩
      rw [eq]
      exact mul_ne_zero (mul_ne_zero (by unfold altSign; split <;> decide) hn) (by positivity)
    · intro ρ h
      simp [extract, sums, h]
  · intro m d h
    have coeff (ρ) : altSign d.val * innerZ G (lefschetzChar u m) (u ρ) =
        (N : ℤ) * m d ρ := by
      rw [single m ρ d (fun i hi => h i hi ρ)]
      unfold altSign
      split <;> ring
    have conc (g) : lefschetzChar u m g = altSign d.val * degChar u m d g := by
      unfold lefschetzChar
      rw [sums, Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
      intro i _ hi
      simp [degChar, sums, h i hi]
    have norm : innerZ G (lefschetzChar u m) (lefschetzChar u m) =
        (N : ℤ) * sumFin (fun ρ => (m d ρ : ℤ) * m d ρ) := by
      have e : lefschetzChar u m = fun g =>
          sumFin (fun ρ => (altSign d.val * (m d ρ : ℤ)) * u ρ g) := by
        funext g
        rw [conc]
        simp only [degChar, sums, Finset.mul_sum, mul_assoc]
      conv_lhs => arg 3; rw [e]
      rw [rightSum G (fun ρ => altSign d.val * (m d ρ : ℤ)) u, sums, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      linear_combination (m d ρ : ℤ) * coeff ρ
    refine ⟨coeff, norm, ?_⟩
    rw [norm, sums, ← squares]
    exact ⟨fun e => mul_left_cancel₀ hn (e.trans (mul_one _).symm), fun e => by rw [e,mul_one]⟩
  · intro hd hr
    let j : Fin (D+1) := ⟨1,by omega⟩
    let m : Fin (D+1) → Fin r → ℕ := fun i _ =>
      (if i = 0 then 1 else 0) + (if i = j then 1 else 0)
    refine ⟨m, fun _ _ => 0, ?_, ?_⟩
    · intro e
      have he := congrFun (congrFun e 0) ⟨0,hr⟩
      simp [m,j] at he
    · intro g
      have e (i : Fin (D+1)) : degChar u m i g =
          ((if i = 0 then 1 else 0 : ℤ) + (if i = j then 1 else 0)) * ∑ ρ, u ρ g := by
        simp [degChar, sums, m, Finset.mul_sum, apply_ite Nat.cast]
      simp only [lefschetzChar, sums, e]
      simp [degChar, sums, add_mul, mul_add, ite_mul, mul_ite, Finset.sum_add_distrib,
        altSign, j]


def points : Fin 6 → F4 × F4 :=
  ![(.z1,.w),(.z1,.w2),(.w,.z1),(.w,.w2),(.w2,.z1),(.w2,.w)]

deriving instance DecidableEq for SL2Mat

theorem small :
    ((∀ i : Fin 6, IsSL2Fixed f4FrobRing (sl2F2Mat i)) ∧
      (∀ g : SL2Mat F4, IsSL2Fixed f4FrobRing g →
        ∃ i : Fin 6, sl2F2Mat i = g ∧ ∀ j : Fin 6, sl2F2Mat j = g → j = i) ∧
      (∀ i j : Fin 6, sl2F2Mat (sl2F2Group.mul i j) = sl2MatMul f4FrobRing (sl2F2Mat i) (sl2F2Mat j)) ∧
      (∃ pts : Fin 6 → F4 × F4,
        (∀ i j, pts i = pts j → i = j) ∧
        (∀ i, OnDrinfeldCurve f4FrobRing (pts i)) ∧
        (∀ p, OnDrinfeldCurve f4FrobRing p → ∃ i, pts i = p)) ∧
      (∀ t : F4, IsCoxeterTorus f4FrobRing t ↔ (t = .z1 ∨ t = .w ∨ t = .w2)) ∧
      IsOrthonormal sl2F2Group sl2F2Irred ∧
      sumFin (fun ρ : Fin 3 => sl2F2Irred ρ sl2F2Group.one * sl2F2Irred ρ sl2F2Group.one) = 6 ∧
      (∀ g : Fin 6, degChar sl2F2Irred multX1 ⟨0, by decide⟩ g = sl2F2PermChar g) ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multX1) (lefschetzChar sl2F2Irred multX1) = 12 ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsTriv) (lefschetzChar sl2F2Irred multXsTriv) = 12 ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multX1) (lefschetzChar sl2F2Irred multXsTriv) = 0 ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsCusp) (lefschetzChar sl2F2Irred multXsCusp) = 6 ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsCusp) (lefschetzChar sl2F2Irred multX1) = 0 ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsCusp) (lefschetzChar sl2F2Irred multXsTriv) = 0 ∧
      (∀ ρ : Fin 3, ∃ i : Fin 3, 0 < multX1 i ρ ∨ 0 < multXsTriv i ρ ∨ 0 < multXsCusp i ρ)) := by
  refine ⟨?_, ?_, ?_, ⟨points, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsSL2Fixed
    decide +kernel
  · rintro ⟨a,b,c,d⟩
    unfold IsSL2Fixed
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · decide +kernel
  · decide +kernel
  · unfold OnDrinfeldCurve
    decide +kernel
  · rintro ⟨a,b⟩
    unfold OnDrinfeldCurve
    cases a <;> cases b <;> decide
  · intro t
    unfold IsCoxeterTorus
    cases t <;> decide
  · unfold IsOrthonormal
    decide +kernel
  all_goals decide +kernel

end OMA.Aux_mo_479841

theorem OMA.solution : type_of% @OMA.S_mo_479841.main := by
  exact ⟨OMA.Aux_mo_479841.geo, OMA.Aux_mo_479841.perm, OMA.Aux_mo_479841.chars,
    OMA.Aux_mo_479841.small⟩
