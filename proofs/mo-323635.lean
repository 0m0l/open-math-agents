import OMAStatements.S_mo_323635
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_mo_323635

namespace OMA.P_mo_323635

lemma homologyZero (C : ChainCpx) (h : ∀ x, (C.d 0).toFun x = (C.obj 0).zero) :
    Homology0Iso C (C.obj 0) := by
  refine ⟨⟨id, fun _ _ => rfl⟩, fun h => ⟨h, rfl⟩, fun z => ?_⟩
  exact ⟨fun hz => ⟨(C.obj 1).zero, (h _).trans hz.symm⟩,
    fun ⟨b, hb⟩ => hb.symm.trans (h b)⟩

lemma muExact (p q : ℤ) (x : quadEnvAb.Carrier)
    (h : (quadEnvMu p q).toFun x = quadRingAb.zero) :
    ∃ y, (quadEnvMulU p q).toFun y = x := by
  obtain ⟨a,b,c,d⟩ := x
  change (a - q*d, b+c-p*d) = (0,0) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  refine ⟨(b,0,d,0), ?_⟩
  change (-q*0+q*d, b-p*0+q*0, -b+p*d-q*0, -0+d) = (a,b,c,d)
  simp only [Prod.mk.injEq]
  constructor
  · linear_combination -h₁
  constructor
  · ring
  constructor
  · linear_combination -h₂
  · ring

lemma resExact (p q : ℤ) (k : ℕ) : IsExactAt (quadFreeRes p q) k := by
  intro x h
  cases k with
  | zero => exact muExact p q x h
  | succ k =>
    change (if k % 2 = 0 then quadEnvMulU p q else quadEnvMulV p q).toFun x =
      quadEnvAb.zero at h
    change ∃ y, (if (k+1) % 2 = 0 then quadEnvMulU p q else quadEnvMulV p q).toFun y = x
    by_cases hk : k % 2 = 0
    · rw [if_pos hk] at h
      rw [if_neg (show (k+1) % 2 ≠ 0 by omega)]
      obtain ⟨a,b,c,d⟩ := x
      change (-q*b+q*c, a-p*b+q*d, -a+p*c-q*d, -b+c) = (0,0,0,0) at h
      simp only [Prod.mk.injEq] at h
      refine ⟨(b,d,0,0), ?_⟩
      change (p*b-q*d-q*0, b-q*0, b-q*0, d+0-p*0) = (a,b,c,d)
      simp only [Prod.mk.injEq]
      exact ⟨by linear_combination -h.2.1, by ring, by linear_combination -h.2.2.2, by ring⟩
    · rw [if_neg hk] at h
      rw [if_pos (show (k+1) % 2 = 0 by omega)]
      apply muExact
      obtain ⟨a,b,c,d⟩ := x
      change (p*a-q*b-q*c, a-q*d, a-q*d, b+c-p*d) = (0,0,0,0) at h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 h.2.2.2

lemma quadExact (p q : ℤ) (n : ℕ)
    (h : Int.gcd (p^2 - 4*q) n = 1) (k : ℕ) : IsExactAt (hochschildQuad p q n) k := by
  let D := (quadDerivMul p q n).toFun
  let s : ZMod n := Int.gcdA (p^2 - 4*q) n
  have hs : ((p : ZMod n)^2 - 4*(q : ZMod n)) * s = 1 := by
    have hb := Int.gcd_eq_gcd_ab (p^2 - 4*q) (n : ℤ)
    rw [h] at hb
    have hc := congrArg (fun x : ℤ => (x : ZMod n)) hb
    simpa [s, ZMod.natCast_self] using hc.symm
  let F (x : ZMod n × ZMod n) : ZMod n × ZMod n := (x.1*s,x.2*s)
  have invL (x : ZMod n × ZMod n) : F (D (D x)) = x := by
    apply Prod.ext <;> dsimp [D, F, quadDerivMul] <;> first
      | linear_combination x.1 * hs
      | linear_combination x.2 * hs
  have invR (x : ZMod n × ZMod n) : D (D (F x)) = x := by
    apply Prod.ext <;> dsimp [D, F, quadDerivMul] <;> first
      | linear_combination x.1 * hs
      | linear_combination x.2 * hs
  intro x hx
  by_cases hk : k % 2 = 0
  · have hk' : (k+1) % 2 ≠ 0 := by omega
    exact ⟨D (F x), by simpa [hochschildQuad, hk', D] using invR x⟩
  · have hk' : (k+1) % 2 = 0 := by omega
    have hz : D x = (0,0) := by simpa [hochschildQuad, hk, zmodSqAb, D] using hx
    have he := invL x
    rw [hz] at he
    refine ⟨(0,0), ?_⟩
    simpa [hochschildQuad, hk', zmodSqAb, F, D, quadDerivMul] using he

lemma gaussianEven (m : ℕ) (hm : 0 < m) (k : ℕ) :
    HomologySuccIso (hochschildQuad 0 1 (2*m)) k (zmodSqAb 2) := by
  letI : NeZero (2*m) := ⟨by omega⟩
  let T := ZMod (2*m)
  let r : T →+* ZMod 2 := ZMod.castHom ⟨m,rfl⟩ _
  have rs := ZMod.castHom_surjective (show 2 ∣ 2*m from ⟨m,rfl⟩)
  have rk (a : T) : r a = 0 ↔ ∃ b : T, 2*b = a := by
    constructor
    · obtain ⟨j,hj⟩ := ZMod.intCast_surjective a
      intro ha
      rw [← hj, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
      obtain ⟨b,hb⟩ := ha
      refine ⟨(b : T), ?_⟩
      rw [← hj, hb]
      push_cast
      rfl
    · rintro ⟨b,rfl⟩
      have htwo : r (2 : T) = 0 := by
        exact (map_natCast r 2).trans (by decide)
      rw [map_mul, htwo, zero_mul]
  have deriv (x : T × T) : (quadDerivMul 0 1 (2*m)).toFun x = (-(2*x.2), 2*x.1) := by
    simp [quadDerivMul] <;> rfl
  by_cases hk : k % 2 = 0
  · have hk' : (k+1) % 2 ≠ 0 := by omega
    refine ⟨fun x => (r x.1,r x.2), ?_, ?_, ?_⟩
    · intro x y _ _
      exact Prod.ext (map_add r _ _) (map_add r _ _)
    · intro h
      obtain ⟨a,ha⟩ := rs h.1
      obtain ⟨b,hb⟩ := rs h.2
      exact ⟨(a,b), by simp [hochschildQuad,hk], Prod.ext ha hb⟩
    · intro z _
      change (r z.1,r z.2) = (0,0) ↔ _
      change (r z.1,r z.2) = (0,0) ↔ ∃ b : T × T,
        (if (k+1) % 2 = 0 then ⟨fun _ => (zmodSqAb (2*m)).zero, fun _ _ => ((zmodSqAb (2*m)).zero_add _).symm⟩ else quadDerivMul 0 1 (2*m)).toFun b = z
      rw [show (∃ b : T × T, (if (k+1) % 2 = 0 then ⟨fun _ => (zmodSqAb (2*m)).zero, fun _ _ => ((zmodSqAb (2*m)).zero_add _).symm⟩ else quadDerivMul 0 1 (2*m)).toFun b = z)
          ↔ ∃ b : T × T, -(2*b.2) = z.1 ∧ 2*b.1 = z.2 by
        rw [if_neg hk']
        simp only [deriv]
        exact exists_congr (fun b => ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
          fun h => Prod.ext h.1 h.2⟩)]
      simp only [Prod.mk.injEq, rk]
      exact ⟨fun ⟨⟨a,ha⟩,⟨b,hb⟩⟩ => ⟨(b,-a), by rw [mul_neg, neg_neg]; exact ha,hb⟩,
        fun ⟨b,h₁,h₂⟩ => ⟨⟨-b.2, by rw [mul_neg]; exact h₁⟩,⟨b.1,h₂⟩⟩⟩
  · have hk' : (k+1) % 2 = 0 := by omega
    let g (x : T) : ZMod 2 := if x = 0 then 0 else 1
    let t : T := (m : ZMod (2*m))
    have tn : t ≠ 0 := by
      intro ht
      have hv := ZMod.val_cast_of_lt (n := 2*m) (a := m) (by omega)
      rw [show (m : ZMod (2*m)) = 0 from ht, ZMod.val_zero] at hv
      omega
    have tt : t + t = 0 := by
      rw [← two_mul]
      change (2 : ZMod (2*m)) * (m : ZMod (2*m)) = 0
      exact (Nat.cast_mul (α := ZMod (2*m)) 2 m).symm.trans (ZMod.natCast_self _)
    have casesT (x : T) (hx : 2*x = 0) : x = 0 ∨ x = t := by
      have hx' : -x = x := neg_eq_iff_add_eq_zero.mpr (by rwa [← two_mul])
      rcases (ZMod.neg_eq_self_iff x).mp hx' with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [t, show x.val = m by omega] using x.natCast_zmod_val.symm)
    have ga (x y : T) (hx : 2*x = 0) (hy : 2*y = 0) : g (x+y) = g x + g y := by
      rcases casesT x hx with rfl | rfl <;> rcases casesT y hy with rfl | rfl
      all_goals simp [g, tn, tt] <;> decide
    have cyc (x : T × T) :
        (quadDerivMul 0 1 (2*m)).toFun x = (0,0) ↔ 2*x.1 = 0 ∧ 2*x.2 = 0 := by
      rw [deriv]
      change (-(2*x.2), 2*x.1) = ((0 : T), (0 : T)) ↔ _
      simp only [Prod.mk.injEq, neg_eq_zero, and_comm]
    refine ⟨fun x => (g x.1,g x.2), ?_, ?_, ?_⟩
    · intro x y hx hy
      have hx' := (cyc x).mp (by simpa [hochschildQuad,hk,zmodSqAb] using hx)
      have hy' := (cyc y).mp (by simpa [hochschildQuad,hk,zmodSqAb] using hy)
      exact Prod.ext (ga _ _ hx'.1 hy'.1) (ga _ _ hx'.2 hy'.2)
    · have liftG (a : ZMod 2) : ∃ x : T, 2*x = 0 ∧ g x = a := by
        have ha : a = 0 ∨ a = 1 := by
          have hv := ZMod.val_lt a
          have he := a.natCast_zmod_val
          rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h <;> simp [h] at he
          · exact Or.inl he.symm
          · exact Or.inr he.symm
        rcases ha with rfl | rfl
        · exact ⟨0, by simp, by simp [g]⟩
        · exact ⟨t, by rwa [two_mul], by simp [g,tn]⟩
      intro h
      obtain ⟨a,ha,ha'⟩ := liftG h.1
      obtain ⟨b,hb,hb'⟩ := liftG h.2
      exact ⟨(a,b), by simpa [hochschildQuad,hk,zmodSqAb] using (cyc (a,b)).mpr ⟨ha,hb⟩,
        Prod.ext ha' hb'⟩
    · intro z _
      have gz (x : T) : g x = 0 ↔ x = 0 := by by_cases h : x = 0 <;> simp [g,h]
      change (g z.1,g z.2) = (0,0) ↔ _
      simp only [hochschildQuad, hk', if_true, Prod.mk.injEq, gz]
      exact ⟨fun ⟨ha,hb⟩ => ⟨(0,0), Prod.ext ha.symm hb.symm⟩,
        fun ⟨_,h⟩ => ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩⟩

end OMA.P_mo_323635

open OMA.P_mo_323635

theorem OMA.solution : type_of% @OMA.S_mo_323635.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _
    refine ⟨homologyZero _ (fun _ => rfl), ?_⟩
    intro k x hx
    by_cases hk : k % 2 = 0
    · have hk' : (k+1) % 2 ≠ 0 := by omega
      exact ⟨x, by simp [hochschildZ,hk'] <;> rfl⟩
    · have hk' : (k+1) % 2 = 0 := by omega
      exact ⟨(zmodAb n).zero, by simpa [hochschildZ,hk,hk'] using hx.symm⟩
  · intro p q
    exact ⟨fun y => ⟨(y.1,y.2,0,0), by change (y.1-q*0,y.2+0-p*0) = y; simp <;> rfl⟩, resExact p q⟩
  · intro p q n _
    exact ⟨homologyZero _ (fun _ => rfl), fun h => quadExact p q n h⟩
  · intro n hn
    constructor
    · intro h
      apply quadExact
      change Nat.Coprime 4 n
      have h₂ : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ⟨n/2, by omega⟩
      exact h₂.pow_left 2
    · intro h k
      obtain ⟨m, rfl⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero h
      exact gaussianEven m (by omega) k
