import OMAStatements.S_mo_498503
import Mathlib

open OMA.S_mo_498503

namespace OMA.P_mo_498503

lemma foldsum (xs : List Int) : xs.foldr (· + ·) 0 = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma pair_add {d : Nat} (a b u : Lat d) :
    pair (latAdd a b) u = pair a u + pair b u := by
  simp [pair, foldsum, List.sum_ofFn, latAdd, add_mul, Finset.sum_add_distrib]

lemma pair_sub {d : Nat} (a b u : Lat d) :
    pair (latSub a b) u = pair a u - pair b u := by
  simp [pair, foldsum, List.sum_ofFn, latSub, sub_mul, Finset.sum_sub_distrib]

lemma pair_zero {d : Nat} (u : Lat d) : pair latZero u = 0 := by
  simp [pair, foldsum, List.sum_ofFn, latZero]

lemma valid {d k : Nat} {F : Fan d k} {K : Lat d → Prop}
    (hK : IsSubLat K) {m : Fin k → Lat d} (hm : IsSupportFn F m) :
    IsEqvToricBundle F K (toBundle m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j u hu
    change pair (latSub (m i) (m j)) u = 0
    rw [pair_sub, hm i j u hu, sub_self]
  · intro i j l
    funext t
    simp [toBundle, latAdd, latSub]
  · intro i j
    convert hK.1 using 1
    funext t
    simp [toBundle, latSub, latZero]

lemma surj {d k : Nat} (hk : 0 < k) {F : Fan d k} {K : Lat d → Prop}
    {B : ToricCocycle d k} (hb : IsEqvToricBundle F K B) :
    ∃ m, IsSupportFn F m ∧ EqvIso F K (toBundle m) B := by
  let r : Fin k := ⟨0, hk⟩
  let m : Fin k → Lat d := fun i => latAdd (B.g i r) (B.w r)
  have hg (i j : Fin k) : latSub (m i) (m j) = B.g i j := by
    have e := congrFun (hb.2.1 i j r)
    funext t
    specialize e t
    simp [m, latAdd, latSub] at *
    omega
  refine ⟨m, ?_, ⟨sfZero, ?_, ?_, ?_⟩⟩
  · intro i j u hu
    have e := hb.1 i j u hu
    rw [← hg, pair_sub] at e
    omega
  · intro i u _
    exact pair_zero u
  · intro i j
    rw [show (toBundle m).g i j = B.g i j from hg i j]
    funext t
    simp [latAdd, latSub, sfZero, latZero]
  · intro i
    convert hb.2.2 i r using 1
    funext t
    simp [toBundle, m, latAdd, latSub, sfZero, latZero]
    omega

lemma kernel {d k : Nat} (hk : 0 < k) {F : Fan d k} {K : Lat d → Prop}
    (m n : Fin k → Lat d) :
    EqvIso F K (toBundle m) (toBundle n) ↔
      ∃ c : Lat d, K c ∧ SFEquiv F n (sfAdd m (constSF c)) := by
  constructor
  · rintro ⟨h, hz, hg, hw⟩
    let r : Fin k := ⟨0, hk⟩
    let c := latSub (latSub (n r) (m r)) (h r)
    refine ⟨c, hw r, ?_⟩
    intro i u hu
    have e : n i = latAdd (latAdd (m i) c) (h i) := by
      funext t
      have q := congrFun (hg i r) t
      simp [toBundle, latAdd, latSub, c] at *
      omega
    change pair (n i) u = pair (latAdd (m i) c) u
    rw [e, pair_add, hz i u hu, add_zero]
  · rintro ⟨c, hc, he⟩
    let h : Fin k → Lat d := fun i => latSub (latSub (n i) (m i)) c
    refine ⟨h, ?_, ?_, ?_⟩
    · intro i u hu
      have e := he i u hu
      change pair (n i) u = pair (latAdd (m i) c) u at e
      rw [pair_add] at e
      simp [h, pair_sub]
      omega
    · intro i j
      funext t
      simp [h, toBundle, latAdd, latSub]
      omega
    · intro i
      convert hc using 1
      funext t
      simp [toBundle, h, latSub]

lemma iso_simple {d k : Nat} {F : Fan d k} {K : Lat d → Prop}
    (hK : IsSubLat K) {B C : ToricCocycle d k}
    (hg : B.g = C.g) (hw : B.w = C.w) : EqvIso F K B C := by
  refine ⟨sfZero, ?_, ?_, ?_⟩
  · intro i u _
    exact pair_zero u
  · intro i j
    rw [hg]
    funext t
    simp [latAdd, latSub, sfZero, latZero]
  · intro i
    rw [hw]
    convert hK.1 using 1
    funext t
    simp [latSub, sfZero, latZero]

lemma pvalid (a b : Int) : IsSupportFn P1Fan (sfP1 a b) := by
  intro i j u hu
  by_cases e : i = j
  · subst j
    rfl
  · simp [P1Fan, e] at hu

lemma fullK (d : Nat) : IsSubLat (fullSubLat d) := by
  exact ⟨trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩

lemma evenK : IsSubLat evenSubLat := by
  refine ⟨⟨0, by simp [latZero]⟩, ?_, ?_⟩
  · rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s+t, ?_⟩
    simp only [latAdd, hs, ht]
    omega
  · rintro a ⟨s, hs⟩
    refine ⟨-s, ?_⟩
    simp only [latNeg, hs]
    omega

lemma pzero {K : Lat 1 → Prop} (hK : IsSubLat K) (a b : Int) :
    EqvIso P1Fan K (toBundle (sfP1 a b)) zeroBundle ↔
      ∃ c : Lat 1, K c ∧ SFEquiv P1Fan (sfZero : Fin 2 → Lat 1)
        (sfAdd (sfP1 a b) (constSF c)) := by
  have e : (toBundle (sfZero : Fin 2 → Lat 1)) = zeroBundle := by
    rfl
  rw [← e]
  exact kernel (by decide) _ _

lemma pchar (a b : Int) (c : Lat 1) :
    SFEquiv P1Fan (sfZero : Fin 2 → Lat 1) (sfAdd (sfP1 a b) (constSF c)) ↔
      a + c 0 = 0 ∧ b + c 0 = 0 := by
  constructor
  · intro h
    have e := h 0 (fun _ => 1) (by change _ ∈ [_]; exact List.Mem.head _)
    have f := h 1 (fun _ => -1) (by change _ ∈ [_]; exact List.Mem.head _)
    simp [pair, sfZero, latZero, sfAdd, sfP1, constSF, latAdd, List.ofFn_succ] at e f
    omega
  · rintro ⟨ha,hb⟩ i u hu
    change pair latZero u = pair (latAdd (sfP1 a b i) c) u
    have e : latAdd (sfP1 a b i) c = latZero := by
      fin_cases i <;> funext t <;> fin_cases t <;>
        simp [latAdd, sfP1, latZero, ha, hb]
    rw [e]

end OMA.P_mo_498503

open OMA.P_mo_498503

theorem OMA.solution : type_of% @OMA.S_mo_498503.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d k hk F hF K hK
    refine ⟨fun _ hm => valid hK hm, fun _ hb => surj hk hb,
      fun m n _ _ => kernel hk m n, ?_⟩
    intro m n
    refine ⟨iso_simple hK ?_ rfl, iso_simple hK ?_ rfl, iso_simple hK ?_ rfl⟩
    all_goals
      funext i j t
      simp [toBundle, sfZero, zeroBundle, addBundle, negBundle, sfAdd, sfNeg,
        latZero, latAdd, latSub, latNeg]
      <;> omega
  · intro d k hk F hF
    refine ⟨?_, ?_, ?_⟩
    · intro m n _ _
      rw [kernel hk]
      constructor
      · rintro ⟨c, hc, he⟩
        change c = latZero at hc
        subst c
        intro i u hu
        have e := he i u hu
        change pair (n i) u = pair (latAdd (m i) latZero) u at e
        simpa [pair_add, pair_zero] using e.symm
      · intro he
        refine ⟨latZero, rfl, ?_⟩
        intro i u hu
        change pair (n i) u = pair (latAdd (m i) latZero) u
        simpa [pair_add, pair_zero] using (he i u hu).symm
    · intro m n _ _
      rw [kernel hk]
      exact ⟨fun ⟨c, _, he⟩ => ⟨c, he⟩, fun ⟨c, he⟩ => ⟨c, trivial, he⟩⟩
    · intro K₁ K₂ h₁ h₂ hinc B hb
      obtain ⟨m, hm, hi⟩ := surj hk hb
      exact ⟨toBundle m, valid h₂ hm, hi⟩
  · refine ⟨?_, evenK, pvalid 1 1, pvalid 2 2, pvalid 1 0, ?_, ?_, ?_, ?_⟩
    · intro i j u hu
      by_cases e : i = j
      · subst j
        exact ⟨by simpa [P1Fan] using hu, by simpa [P1Fan] using hu⟩
      · simp [P1Fan, e] at hu
    · rw [pzero (fullK 1)]
      exact ⟨fun _ => -1, trivial, (pchar _ _ _).2 (by decide)⟩
    · rw [pzero evenK]
      rintro ⟨c, ⟨t, ht⟩, he⟩
      obtain ⟨h, _⟩ := (pchar _ _ _).1 he
      change c 0 = 2 * t at ht
      omega
    · rw [pzero evenK]
      exact ⟨fun _ => -2, ⟨-1, by decide⟩, (pchar _ _ _).2 (by decide)⟩
    · rw [pzero (fullK 1)]
      rintro ⟨c, _, he⟩
      obtain ⟨h, h'⟩ := (pchar _ _ _).1 he
      omega
