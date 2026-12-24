import OMAStatements.S_mo_301160
import Mathlib
-- Credit: @pankajarm
namespace OMA.P301160
open OMA.S_mo_301160

theorem act_add' {r s : ℕ} (A : Mat r s) (x y : Vec r) :
    act A (x + y) = act A x + act A y := by
  funext i; simp [act, mul_add, Finset.sum_add_distrib]

theorem act_neg' {r s : ℕ} (A : Mat r s) (x : Vec r) :
    act A (-x) = - act A x := by
  funext i; simp [act, Finset.sum_neg_distrib]

theorem act_sub' {r s : ℕ} (A : Mat r s) (x y : Vec r) :
    act A (x - y) = act A x - act A y := by
  rw [sub_eq_add_neg, act_add', act_neg', ← sub_eq_add_neg]

theorem act_zero' {r s : ℕ} (A : Mat r s) : act A (0 : Vec r) = 0 := by
  funext i; simp [act]

theorem step_add' {a b c d : ℕ} (bd : Mat a c) (du : Mat b c) (de : Mat b d)
    (x y : PairV a b) : step bd du de (x + y) = step bd du de x + step bd du de y := by
  simp only [step, Prod.fst_add, Prod.snd_add, act_add']
  ext i <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply] <;> ring

theorem step_sub' {a b c d : ℕ} (bd : Mat a c) (du : Mat b c) (de : Mat b d)
    (x y : PairV a b) : step bd du de (x - y) = step bd du de x - step bd du de y := by
  simp only [step, Prod.fst_sub, Prod.snd_sub, act_sub']
  ext i <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply] <;> ring

theorem exact_of_local {k a b c d e g : ℕ} (I : Layers k a b) (J : Layers k c d)
    (K : Layers k e g) (f : PairV a b → PairV c d) (h : PairV c d → PairV e g)
    (hf : ∀ x y, f (x + y) = f x + f y) (hh : ∀ x y, h (x - y) = h x - h y)
    (hfh : ∀ x, h (f x) = 0) (LD : LocalData I J K f h) :
    ∀ n i, i + n = k → ∀ y, Below J i y → h y = 0 → ∃ x, f x = y := by
  have f0 : f 0 = 0 := by
    have := hf 0 0; simp at this; exact this
  intro n
  induction n with
  | zero =>
    intro i hi y hy _
    refine ⟨0, ?_⟩
    rw [f0]
    obtain ⟨h1, h2⟩ := hy
    ext j
    · simp only [Prod.fst_zero, Pi.zero_apply]; exact (h1 j (by have := (J.first j).isLt; omega)).symm
    · simp only [Prod.snd_zero, Pi.zero_apply]; exact (h2 j (by have := (J.second j).isLt; omega)).symm
  | succ n ih =>
    intro i hi y hy hy0
    have hik : i < k := by omega
    set z := sliceAt J i y with hz
    have hyz : Below J (i+1) (y - z) := by
      constructor
      · intro j hj
        simp only [hz, sliceAt, Prod.fst_sub, Pi.sub_apply]
        by_cases hji : (J.first j).val = i
        · simp [hji]
        · simp [hji, hy.1 j (by omega)]
      · intro j hj
        simp only [hz, sliceAt, Prod.snd_sub, Pi.sub_apply]
        by_cases hji : (J.second j).val = i
        · simp [hji]
        · simp [hji, hy.2 j (by omega)]
    have hK := LD.2.1 (i+1) _ hyz
    have hzK : sliceAt K i (h z) = 0 := by
      have e1 : h z = h y - h (y - z) := by
        rw [← hh]; congr 1; abel
      rw [e1, hy0]
      ext j
      · simp only [sliceAt, Prod.fst_sub, Prod.fst_zero, Pi.sub_apply, Pi.zero_apply]
        split_ifs with hji
        · simp [hK.1 j (by omega)]
        · rfl
      · simp only [sliceAt, Prod.snd_sub, Prod.snd_zero, Pi.sub_apply, Pi.zero_apply]
        split_ifs with hji
        · simp [hK.2 j (by omega)]
        · rfl
    obtain ⟨x0, hx0⟩ := LD.2.2 i hik y hzK
    set x' := sliceAt I i x0 with hx'
    have hbx : Below I i x' := by
      constructor
      · intro j hj; simp only [hx', sliceAt]; rw [if_neg (by omega)]
      · intro j hj; simp only [hx', sliceAt]; rw [if_neg (by omega)]
    have hfx := LD.1 i x' hbx
    have hy' : Below J (i+1) (y - f x') := by
      constructor
      · intro j hj
        simp only [Prod.fst_sub, Pi.sub_apply]
        by_cases hji : (J.first j).val = i
        · have := congrArg (fun p => p.1 j) hx0
          simp only [sliceAt, hji, if_true] at this
          rw [this]; simp
        · rw [hy.1 j (by omega), hfx.1 j (by omega)]; simp
      · intro j hj
        simp only [Prod.snd_sub, Pi.sub_apply]
        by_cases hji : (J.second j).val = i
        · have := congrArg (fun p => p.2 j) hx0
          simp only [sliceAt, hji, if_true] at this
          rw [this]; simp
        · rw [hy.2 j (by omega), hfx.2 j (by omega)]; simp
    have hh' : h (y - f x') = 0 := by rw [hh, hy0, hfh]; simp
    obtain ⟨x'', hx''⟩ := ih (i+1) (by omega) _ hy' hh'
    exact ⟨x' + x'', by rw [hf, hx'']; abel⟩

theorem exact_global {k a b c d e g : ℕ} (I : Layers k a b) (J : Layers k c d)
    (K : Layers k e g) (f : PairV a b → PairV c d) (h : PairV c d → PairV e g)
    (hf : ∀ x y, f (x + y) = f x + f y) (hh : ∀ x y, h (x - y) = h x - h y)
    (hfh : ∀ x, h (f x) = 0) (LD : LocalData I J K f h) :
    ∀ y, h y = 0 → ∃ x, f x = y := by
  intro y hy
  refine exact_of_local I J K f h hf hh hfh LD k 0 (by omega) y ⟨?_, ?_⟩ hy
  · intro j hj; omega
  · intro j hj; omega

theorem comp1 {U V : Block} (A : ChainMatrix U V) (o : LocalOrientation A) (x) :
    step V.incoming A.now U.outgoing (step o.before A.prev U.incoming x) = 0 := by
  simp only [step]
  rw [act_sub', A.left, U.sq, o.before_sq]
  ext i <;> simp

theorem comp2 {U V : Block} (A : ChainMatrix U V) (o : LocalOrientation A) (x) :
    step V.outgoing A.nextMat o.after (step V.incoming A.now U.outgoing x) = 0 := by
  simp only [step]
  rw [act_sub', A.right, V.sq, o.after_sq]
  ext i <;> simp

theorem surj {U V : Block} (A : ChainMatrix U V) (o : LocalOrientation A) (c : Vec V.size)
    (hc : S_mo_301160.Cycle V c) : ∃ u b, act U.outgoing u = 0 ∧ act A.now u = c + act V.incoming b := by
  obtain ⟨x, hx⟩ := exact_global o.I o.J o.K _ _ (step_add' _ _ _) (step_sub' _ _ _)
    (comp2 A o) o.second (c, 0) (by
      simp only [step, act_zero']
      unfold S_mo_301160.Cycle at hc
      rw [hc]; ext i <;> simp)
  refine ⟨x.2, x.1, ?_, ?_⟩
  · have := congrArg Prod.snd hx; simpa [step] using this
  · have := congrArg Prod.fst hx
    simp only [step] at this
    rw [← this]; abel

theorem inj {U V : Block} (A : ChainMatrix U V) (o : LocalOrientation A) (u v : Vec U.size)
    (hu : S_mo_301160.Cycle U u) (hv : S_mo_301160.Cycle U v) (b : Vec V.prev)
    (huv : act A.now u = act A.now v + act V.incoming b) :
    ∃ x, u = v + act U.incoming x := by
  obtain ⟨x, hx⟩ := exact_global o.L o.I o.J _ _ (step_add' _ _ _) (step_sub' _ _ _)
    (comp1 A o) o.first (b, u - v) (by
      simp only [step, act_sub']
      unfold S_mo_301160.Cycle at hu hv
      rw [hu, hv, huv]; ext i <;> simp)
  refine ⟨x.2, ?_⟩
  have := congrArg Prod.snd hx
  simp only [step] at this
  rw [this]; abel


theorem trial_spec (U V : Block) (A : Mat U.size V.size) (c : Vec V.size) (k : ℕ) (u : Vec U.size)
    (h : trial U V A c k = some u) :
    act U.outgoing u = 0 ∧ ∃ b, act A u = c + act V.incoming b := by
  unfold trial at h
  split at h
  · simp at h
  · rename_i u' b' _
    split_ifs at h with hc
    cases h
    exact ⟨hc.1, b', hc.2⟩

theorem search_spec (U V : Block) (A : Mat U.size V.size) (c : Vec V.size) :
    ∀ k u, search U V A c k = some u →
    act U.outgoing u = 0 ∧ ∃ b, act A u = c + act V.incoming b := by
  intro k
  induction k with
  | zero => intro u h; simp [search] at h
  | succ k ih =>
    intro u h
    simp only [search] at h
    cases hs : search U V A c k with
    | none => rw [hs] at h; exact trial_spec U V A c k u (by simpa using h)
    | some w => rw [hs] at h; simp at h; subst h; exact ih w hs

theorem search_mono (U V : Block) (A : Mat U.size V.size) (c : Vec V.size) (k : ℕ)
    (h : (search U V A c k).isSome) : ∀ j ≥ k, (search U V A c j).isSome := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    simp only [search]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ih
    rw [hw]; rfl

theorem search_hit (U V : Block) (A : Mat U.size V.size) (c : Vec V.size) (u : Vec U.size)
    (b : Vec V.prev) (hu : act U.outgoing u = 0) (hb : act A u = c + act V.incoming b) :
    (search U V A c (Encodable.encode (u, b) + 1)).isSome := by
  simp only [search]
  have ht : trial U V A c (Encodable.encode (u, b)) = some u := by
    unfold trial
    rw [Encodable.encodek]
    simp [hu, hb]
  rw [ht]
  cases search U V A c (Encodable.encode (u, b)) <;> rfl

end OMA.P301160

open OMA.S_mo_301160 OMA.P301160 in
theorem OMA.solution : type_of% @OMA.S_mo_301160.main := by
  intro U V T S A P D o c hc
  obtain ⟨u0, b0, hu0, hA0⟩ := surj A o c hc
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Encodable.encode (u0, b0) + 1, ?_⟩
    intro j hj
    have := search_mono U V A.now c _ (search_hit U V A.now c u0 b0 hu0 hA0) j hj
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp this
    exact ⟨act D.now (act P.now u), by simp [run, hu]⟩
  · intro k d hd
    simp only [run] at hd
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨hcu, b, hb⟩ := search_spec U V A.now c k u hu
    refine ⟨?_, ⟨u, hcu, ⟨b, hb⟩, rfl⟩, ?_⟩
    · unfold S_mo_301160.Cycle
      rw [D.right, P.right, hcu, act_zero', act_zero']
    · rintro c' u' ⟨b1, hb1⟩ hu' ⟨b2, hb2⟩
      obtain ⟨x, hx⟩ := inj A o u u' hcu hu' (b - b1 - b2)
        (by rw [hb, hb2, hb1, act_sub', act_sub']; abel)
      refine ⟨act D.prev (act P.prev x), ?_⟩
      rw [hx, act_add', act_add', P.left, D.left]
  · rintro u v hu hv ⟨b, hb⟩
    exact inj A o u v hu hv b hb
