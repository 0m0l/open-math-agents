import OMAStatements.S_mo_477118

open OMA.S_mo_477118

private def c (a b : ℤ) : ZMod 2 := if a = 2 ∧ b = -1 then 1 else 0
private structure W where
  a : ℤ
  s : ZMod 2
private lemma wext {x y : W} (h1 : x.a = y.a) (h2 : x.s = y.s) : x = y := by cases x; cases y; simp_all
private instance : Mul W := ⟨fun x y => ⟨x.a + y.a, x.s + y.s + c x.a y.a⟩⟩
private instance : One W := ⟨⟨0, 0⟩⟩
@[simp] private lemma ma (x y : W) : (x * y).a = x.a + y.a := rfl
@[simp] private lemma ms (x y : W) : (x * y).s = x.s + y.s + c x.a y.a := rfl
@[simp] private lemma oa : (1 : W).a = 0 := rfl
@[simp] private lemma os : (1 : W).s = 0 := rfl
private lemma c0l (b : ℤ) : c 0 b = 0 := by simp [c]
private lemma c0r (a : ℤ) : c a 0 = 0 := by simp [c]
private lemma cn (a : ℤ) : c a (-a) = 0 := by unfold c; split_ifs with h <;> [omega; rfl]
private lemma ts (t : ZMod 2) : t + t = 0 := by revert t; decide

private lemma il : IsLoop W := by
  refine ⟨fun x => wext (by simp) (by simp [c0l]), fun x => wext (by simp) (by simp [c0r]), ?_, ?_⟩
  · intro x y
    refine ⟨⟨y.a - x.a, y.s - x.s - c x.a (y.a - x.a)⟩, wext (by simp) (by simp; ring), fun z hz => ?_⟩
    have h1 := congrArg W.a hz; have h2 := congrArg W.s hz; simp at h1 h2
    have ha : z.a = y.a - x.a := by omega
    exact wext ha (by rw [← ha, ← h2]; ring)
  · intro x y
    refine ⟨⟨y.a - x.a, y.s - x.s - c (y.a - x.a) x.a⟩, wext (by simp) (by simp; ring), fun z hz => ?_⟩
    have h1 := congrArg W.a hz; have h2 := congrArg W.s hz; simp at h1 h2
    have ha : z.a = y.a - x.a := by omega
    exact wext ha (by rw [← ha, ← h2]; ring)

private lemma iv : HasTwoSidedInverses W := fun x => by
  refine ⟨⟨-x.a, -x.s⟩, ⟨wext (by simp) (by simp [cn, ts]), wext (by simp) ?_⟩, fun z ⟨hz, _⟩ => ?_⟩
  · have := cn (-x.a); simp at this; simp [this, ts]
  · have h1 := congrArg W.a hz; have h2 := congrArg W.s hz; simp at h1 h2
    have ha : z.a = -x.a := by omega
    rw [ha, cn] at h2; exact wext ha (by linear_combination h2)

private lemma cp (a : ℤ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : c (m * a) (n * a) = 0 := by
  unfold c
  split_ifs with h
  · exfalso; nlinarith
  · rfl

private lemma mg : MagmaPowAssoc W := fun x =>
  ⟨fun n => ⟨n * x.a, n * x.s⟩, wext (by simp) (by simp),
    fun m n hm hn => wext (by simp; ring) (by simp [cp x.a m n hm hn]; ring)⟩

theorem OMA.solution : type_of% @OMA.S_mo_477118.main := fun h => by
  obtain ⟨p, h1, hp⟩ := h W il iv mg ⟨1, 0⟩
  have e0 := hp 0 1; have e1 := hp (-1) 1; have e2 := hp 1 1; have e3 := hp 2 (-1)
  norm_num at e0 e1 e2 e3; rw [h1] at e0 e1 e2 e3
  have a0 := congrArg W.a e0; have s0 := congrArg W.s e0; simp at a0 s0
  have a0' : (p 0).a = 0 := by omega
  rw [a0', c0l] at s0; have s0' : (p 0).s = 0 := by simpa using s0
  have a1 := congrArg W.a e1; have s1 := congrArg W.s e1; simp at a1 s1
  have a1' : (p (-1)).a = -1 := by omega
  rw [a1', s0', show c (-1) 1 = 0 by simp [c]] at s1
  have s1' : (p (-1)).s = 0 := by simpa using s1
  rw [← e2] at e3; have s3 := congrArg W.s e3; simp [a1', s1', c] at s3
