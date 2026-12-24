import OMAStatements.S_mo_215665
import Mathlib

-- Problem: mo-215665
-- Upstream: https://mathoverflow.net/questions/215665
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P215665
open OMA.S_mo_215665

theorem addLC (G : AbGroup) (a b c : G.Carrier) (h : G.add a b = G.add a c) : b = c := by
  have h2 := congrArg (G.add (G.neg a)) h
  rwa [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h2

theorem addZ (G : AbGroup) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem mapZ {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply addLC B (f.toFun A.zero)
  rw [← f.map_add, A.zero_add, addZ]

theorem mapSum {A B : AbGroup} (f : AbHom A B) (m : Nat) (u : Fin m → A.Carrier) :
    f.toFun (abFinSum A m u) = abFinSum B m (fun i => f.toFun (u i)) := by
  induction m with
  | zero => exact mapZ f
  | succ m ih =>
    show f.toFun (A.add _ _) = B.add _ _
    rw [f.map_add, ih]

theorem step (T : HyperplaneRegularityTower) (k : Int) (h : IsCMRegular T k)
    (hh : IsCMRegularHyp T (k + 1)) : IsCMRegular T (k + 1) := by
  intro i hi
  have h1 := h i hi
  have h2 := hh i hi
  have e : k + 1 - (i : Int) = k - (i : Int) + 1 := by omega
  rw [e] at h2 ⊢
  intro x
  obtain ⟨a, ha⟩ := (T.ex_Hi i (k - i)).2 x (h2 _)
  rw [← ha, h1 a, mapZ]

theorem persist (T : HyperplaneRegularityTower) (m : Int) (h : IsCMRegular T m)
    (hh : ∀ k : Int, m ≤ k → IsCMRegularHyp T k) (k : Int) (hk : m ≤ k) :
    IsCMRegular T k := by
  have key : ∀ n : Nat, IsCMRegular T (m + n) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := step T _ ih (hh _ (by omega))
      have e : m + ((n + 1 : Nat) : Int) = m + n + 1 := by push_cast; ring
      rw [e]; exact this
  have := key (k - m).toNat
  have e : m + ((k - m).toNat : Int) = k := by omega
  rwa [e] at this

theorem surj (T : HyperplaneRegularityTower) (k : Int) (h : IsCMRegular T k)
    (hs : IsSurjHom (hypMulMap T k)) : IsSurjHom (fullMulMap T k) := by
  intro y
  obtain ⟨u, hu⟩ := hs ((T.res 0 (k + 1)).toFun y)
  have h1 : IsZeroAb (T.H 1 (k - 1)) := h 1 le_rfl
  have hl : ∀ j, ∃ s, (T.res 0 k).toFun s = u j := fun j => (T.ex_H0_res k).2 (u j) (h1 _)
  choose s hs using hl
  let S := abFinSum (T.H 0 (k + 1)) T.numOther (fun j => (T.mulOther j k).toFun (s j))
  have hS : (T.res 0 (k + 1)).toFun S = (T.res 0 (k + 1)).toFun y := by
    rw [← hu]
    show (T.res 0 (k + 1)).toFun (abFinSum _ _ _) = abFinSum _ _ _
    rw [mapSum]
    congr 1
    funext j
    rw [T.res_mulOther, hs]
  have hz : (T.res 0 (k + 1)).toFun ((T.H 0 (k + 1)).add ((T.H 0 (k + 1)).neg S) y)
      = (T.HH 0 (k + 1)).zero := by
    rw [(T.res 0 (k + 1)).map_add, ← hS, ← (T.res 0 (k + 1)).map_add,
      (T.H 0 (k + 1)).add_left_neg, mapZ]
  obtain ⟨t, ht⟩ := (T.ex_Hi 0 k).2 _ hz
  refine ⟨(t, s), ?_⟩
  show (T.H 0 (k + 1)).add ((T.mulH 0 k).toFun t) S = y
  rw [ht, (T.H 0 (k + 1)).add_comm, ← (T.H 0 (k + 1)).add_assoc,
    (T.H 0 (k + 1)).add_comm S, (T.H 0 (k + 1)).add_left_neg, (T.H 0 (k + 1)).zero_add]

theorem nsum (m : Nat) (f : Fin m → Nat) : natFinSum m f = ∑ i, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl

theorem degMul {n : Nat} (j : Fin (n + 1)) (m : Mono n) :
    monoDeg (mulVar j m) = monoDeg m + 1 := by
  unfold monoDeg
  rw [nsum, nsum]
  have : ∀ i, mulVar j m i = m i + if i = j then 1 else 0 := by
    intro i; unfold mulVar; split <;> rfl
  simp [this, Finset.sum_add_distrib]

def dv {n : Nat} (j : Fin (n + 1)) (m : Mono n) : Mono n :=
  fun i => if i = j then m i - 1 else m i

theorem mulDv {n : Nat} (j : Fin (n + 1)) (m : Mono n) (h : 1 ≤ m j) :
    mulVar j (dv j m) = m := by
  funext i
  unfold mulVar dv
  by_cases e : i = j
  · subst e; simp; omega
  · simp [e]

theorem useDv {n : Nat} (I : Mono n → Prop) (k : Nat) (m : Mono n) (hd : monoDeg m = k + 1)
    (j : Fin (n + 1)) (h : 1 ≤ m j) (hI : I (dv j m)) :
    ∃ (j : Fin (n + 1)) (m' : Mono n), monoDeg m' = k ∧ I m' ∧ mulVar j m' = m := by
  refine ⟨j, dv j m, ?_, hI, mulDv j m h⟩
  have := degMul j (dv j m)
  rw [mulDv j m h] at this
  omega

theorem leDeg {n : Nat} (m : Mono n) (j : Fin (n + 1)) : m j ≤ monoDeg m := by
  unfold monoDeg
  rw [nsum]
  exact Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem degSingle {n : Nat} (j : Fin (n + 1)) (d : Nat) :
    monoDeg (fun i => if i = j then d else 0 : Mono n) = d := by
  unfold monoDeg
  rw [nsum]
  simp

theorem deg3 (m : Mono 2) : monoDeg m = m 0 + m 1 + m 2 := by
  unfold monoDeg
  rw [nsum, Fin.sum_univ_three]

theorem hyp1 (n d k : Nat) (hk : d ≤ k) : MonoMulSurj n (hypersurfaceIdeal n d) k := by
  intro m hd hI
  change d ≤ m 0 at hI
  by_cases h : d + 1 ≤ m 0
  · refine useDv _ k m hd 0 (by omega) ?_
    show d ≤ dv 0 m 0
    simp [dv]; omega
  · have : ∃ j, j ≠ 0 ∧ 1 ≤ m j := by
      by_contra hc
      have hc' : ∀ j, j ≠ 0 → m j = 0 := by
        intro j hj
        by_contra h0
        exact hc ⟨j, hj, by omega⟩
      have : monoDeg m = m 0 := by
        unfold monoDeg
        rw [nsum]
        exact Finset.sum_eq_single 0 (fun j _ hj => hc' j hj) (by simp)
      omega
    obtain ⟨j, hj, h1⟩ := this
    refine useDv _ k m hd j h1 ?_
    show d ≤ dv j m 0
    simp [dv, hj.symm]; omega

theorem hyp2 (n d : Nat) (h1 : 1 ≤ d) : ¬ MonoMulSurj n (hypersurfaceIdeal n d) (d - 1) := by
  intro h
  obtain ⟨j, m', hd, hI, -⟩ := h (fun i => if i = 0 then d else 0)
    (by rw [degSingle]; omega) (by show d ≤ if (0 : Fin (n + 1)) = 0 then d else 0; simp)
  change d ≤ m' 0 at hI
  have := leDeg m' 0
  omega

theorem col1 (d k : Nat) (h2 : 2 ≤ d) (hk : d ≤ k) : MonoMulSurj 2 (collinearIdeal d) k := by
  intro m hd hI
  change 1 ≤ m 2 ∨ d ≤ m 1 at hI
  have h3 := deg3 m
  by_cases h0 : 1 ≤ m 0
  · refine useDv _ k m hd 0 h0 ?_
    show 1 ≤ dv 0 m 2 ∨ d ≤ dv 0 m 1
    simpa [dv] using hI
  by_cases h : 1 ≤ m 2 ∧ 1 ≤ m 1
  · refine useDv _ k m hd 1 h.2 ?_
    show 1 ≤ dv 1 m 2 ∨ d ≤ dv 1 m 1
    left; simpa [dv] using h.1
  by_cases h' : 1 ≤ m 2
  · refine useDv _ k m hd 2 h' ?_
    show 1 ≤ dv 2 m 2 ∨ d ≤ dv 2 m 1
    left; simp [dv]; omega
  · refine useDv _ k m hd 1 (by omega) ?_
    show 1 ≤ dv 1 m 2 ∨ d ≤ dv 1 m 1
    right; simp [dv]; omega

theorem col2 (d : Nat) (h2 : 2 ≤ d) : ¬ MonoMulSurj 2 (collinearIdeal d) (d - 1) := by
  intro h
  obtain ⟨j, m', hd, hI, he⟩ := h (fun i => if i = 1 then d else 0)
    (by rw [degSingle]; omega)
    (by right; show d ≤ if (1 : Fin 3) = 1 then d else 0; simp)
  change 1 ≤ m' 2 ∨ d ≤ m' 1 at hI
  have h3 := deg3 m'
  have h4 : mulVar j m' 2 = 0 := congrFun he 2
  have h5 : m' 2 ≤ mulVar j m' 2 := by unfold mulVar; split <;> omega
  omega

theorem ext3 (a b : Mono 2) (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem col3 (d k : Nat) : HasHilbertValue 2 (collinearIdeal d) k (collinearHilbert d k) := by
  have hc : ∀ a, a < collinearHilbert d k ↔ a ≤ k ∧ a < d := by
    intro a; unfold collinearHilbert; split <;> omega
  refine ⟨fun a => ![k - a.1, a.1, 0], ?_, ?_, ?_⟩
  · intro a b h
    exact Fin.ext (congrFun h 1)
  · intro a
    have ha := (hc a.1).1 a.2
    constructor
    · rw [deg3]
      show k - a.1 + a.1 + 0 = k
      omega
    · intro h
      change 1 ≤ 0 ∨ d ≤ a.1 at h
      omega
  · intro m hd hI
    change ¬ (1 ≤ m 2 ∨ d ≤ m 1) at hI
    have h3 := deg3 m
    refine ⟨⟨m 1, (hc _).2 (by omega)⟩, ext3 _ _ ?_ rfl ?_⟩
    · show k - m 1 = m 0
      omega
    · show 0 = m 2
      omega

theorem th1 (k : Nat) (hk : 2 ≤ k) : MonoMulSurj 2 thickPoint3Ideal k := by
  intro m hd hI
  change 2 ≤ m 1 + m 2 at hI
  have h3 := deg3 m
  by_cases h0 : 1 ≤ m 0
  · refine useDv _ k m hd 0 h0 ?_
    show 2 ≤ dv 0 m 1 + dv 0 m 2
    simpa [dv] using hI
  by_cases h : 1 ≤ m 1
  · refine useDv _ k m hd 1 h ?_
    show 2 ≤ dv 1 m 1 + dv 1 m 2
    simp [dv]; omega
  · refine useDv _ k m hd 2 (by omega) ?_
    show 2 ≤ dv 2 m 1 + dv 2 m 2
    simp [dv]; omega

theorem th2 (k : Nat) : HasHilbertValue 2 thickPoint3Ideal k (thick3Hilbert k) := by
  have hc : ∀ a, a < thick3Hilbert k ↔ a = 0 ∨ (1 ≤ k ∧ a < 3) := by
    intro a; unfold thick3Hilbert; split <;> omega
  refine ⟨fun a => ![if a.1 = 0 then k else k - 1, if a.1 = 1 then 1 else 0,
    if a.1 = 2 then 1 else 0], ?_, ?_, ?_⟩
  · intro a b h
    have ha := (hc a.1).1 a.2
    have hb := (hc b.1).1 b.2
    have h1 : (if a.1 = 1 then 1 else 0) = (if b.1 = 1 then 1 else 0) := congrFun h 1
    have h2 : (if a.1 = 2 then 1 else 0) = (if b.1 = 2 then 1 else 0) := congrFun h 2
    apply Fin.ext
    split_ifs at h1 h2 <;> omega
  · intro a
    have ha := (hc a.1).1 a.2
    constructor
    · rw [deg3]
      show (if a.1 = 0 then k else k - 1) + (if a.1 = 1 then 1 else 0)
        + (if a.1 = 2 then 1 else 0) = k
      split_ifs <;> omega
    · intro h
      change 2 ≤ (if a.1 = 1 then 1 else 0) + (if a.1 = 2 then 1 else 0) at h
      split_ifs at h <;> omega
  · intro m hd hI
    change ¬ (2 ≤ m 1 + m 2) at hI
    have h3 := deg3 m
    refine ⟨⟨m 1 + 2 * m 2, (hc _).2 (by omega)⟩, ext3 _ _ ?_ ?_ ?_⟩
    · show (if m 1 + 2 * m 2 = 0 then k else k - 1) = m 0
      split_ifs <;> omega
    · show (if m 1 + 2 * m 2 = 1 then 1 else 0) = m 1
      split_ifs <;> omega
    · show (if m 1 + 2 * m 2 = 2 then 1 else 0) = m 2
      split_ifs <;> omega

theorem gotz (d : Nat) (h : Nat → Nat) (h0 : 1 ≤ h 0)
    (hm : ∀ k : Nat, h k ≤ h (k + 1)) (hd : ∀ k : Nat, h k ≤ d)
    (hp : ∀ k : Nat, h (k + 1) = h k → h k = d) (k : Nat) (hk : d - 1 ≤ k) : h k = d := by
  have key : ∀ k, k + 1 ≤ h k ∨ h k = d := by
    intro k
    induction k with
    | zero => left; exact h0
    | succ k ih =>
      have a := hm k
      have b := hd (k + 1)
      by_cases e : h (k + 1) = h k
      · right; rw [e]; exact hp k e
      · omega
  have a := key k
  have b := hd k
  omega

end OMA.P215665

theorem OMA.solution : type_of% @OMA.S_mo_215665.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro T m h hh
    refine ⟨OMA.P215665.persist T m h hh, ?_, ?_⟩
    · intro i hi k hk
      have := OMA.P215665.persist T m h hh (k + i) (by omega) i hi
      rwa [show k + (i : Int) - i = k by omega] at this
    · intro k hk
      exact OMA.P215665.surj T k (OMA.P215665.persist T m h hh k hk)
  · exact fun n d h1 => ⟨fun k hk => OMA.P215665.hyp1 n d k hk, OMA.P215665.hyp2 n d h1⟩
  · exact fun d h2 => ⟨OMA.P215665.col3 d, fun k hk => OMA.P215665.col1 d k h2 hk,
      OMA.P215665.col2 d h2⟩
  · exact OMA.P215665.th2
  · intro k hk
    unfold OMA.S_mo_215665.thick3Hilbert OMA.S_mo_215665.collinearHilbert
    split_ifs <;> omega
  · decide
  · exact OMA.P215665.th1
  · exact fun d h _ h0 hm hd hp k hk => OMA.P215665.gotz d h h0 hm hd hp k hk
