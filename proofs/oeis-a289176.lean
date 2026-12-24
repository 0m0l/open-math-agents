import OMAStatements.S_oeis_a289176

/-!
# OEIS A289176 : a(n)/n converge vers m ∈ [1,8 ; 1,9), et −2 < m − a(n)/n < 1

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Le mot est découpé en unités qui forment un arbre de Galton-Watson déterministe ; des
contrôles finis sur 509 vues (décidés par le noyau) donnent les hypothèses d'un théorème de
renouvellement discret, d'où la densité des 1 et la convergence de a(n)/n.
-/

-- ===== FixedPoint.lean =====

/-!
# OEIS A289176 — existence du point fixe

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Définitions recopiées à l'identique de l'énoncé du site.
-/

namespace OMA.S_oeis_a289176





/-- Outil : si `s.dropLast <+: t`, alors `(l ++ s).dropLast <+: l ++ t`. -/
theorem dropLast_append_prefix (l s t : List ℕ) (h : s.dropLast <+: t) :
    (l ++ s).dropLast <+: l ++ t := by
  by_cases hs : s = []
  · subst hs
    simp only [List.append_nil]
    exact (List.dropLast_prefix l).trans (List.prefix_append l t)
  · rw [List.dropLast_append_of_ne_nil hs]
    exact (List.prefix_append_right_inj l).2 h

/-- Si la paire de tête `x, y` n'est ni `00`, ni `01`, ni `10`, `step` recopie `x`. -/
theorem step_cons_cons (x y : ℕ) (s : List ℕ)
    (h1 : ¬ (x = 0 ∧ y = 0)) (h2 : ¬ (x = 0 ∧ y = 1)) (h3 : ¬ (x = 1 ∧ y = 0)) :
    step (x :: y :: s) = x :: step (y :: s) := by
  rcases x with _ | _ | x <;> rcases y with _ | _ | y <;> simp_all [step]

/-- Si `u` est un préfixe de `v`, alors `step u` privé de sa dernière lettre est un préfixe
de `step v` : seule la dernière lettre de `u` peut être lue différemment. -/
theorem dropLast_step_prefix : ∀ {u v : List ℕ}, u <+: v → (step u).dropLast <+: step v := by
  intro u
  induction u using step.induct with
  | case1 t ih =>
    intro v ⟨r, hr⟩
    subst hr
    have e1 : step (0 :: 0 :: t) = [0, 0, 1, 0] ++ step t := by simp [step]
    have e2 : (0 :: 0 :: t) ++ r = 0 :: 0 :: (t ++ r) := rfl
    have e3 : step (0 :: 0 :: (t ++ r)) = [0, 0, 1, 0] ++ step (t ++ r) := by simp [step]
    rw [e1, e2, e3]
    exact dropLast_append_prefix _ _ _ (ih (List.prefix_append t r))
  | case2 t ih =>
    intro v ⟨r, hr⟩
    subst hr
    have e1 : step (0 :: 1 :: t) = [1, 0, 0] ++ step t := by simp [step]
    have e2 : (0 :: 1 :: t) ++ r = 0 :: 1 :: (t ++ r) := rfl
    have e3 : step (0 :: 1 :: (t ++ r)) = [1, 0, 0] ++ step (t ++ r) := by simp [step]
    rw [e1, e2, e3]
    exact dropLast_append_prefix _ _ _ (ih (List.prefix_append t r))
  | case3 t ih =>
    intro v ⟨r, hr⟩
    subst hr
    have e1 : step (1 :: 0 :: t) = [0, 1, 1] ++ step t := by simp [step]
    have e2 : (1 :: 0 :: t) ++ r = 1 :: 0 :: (t ++ r) := rfl
    have e3 : step (1 :: 0 :: (t ++ r)) = [0, 1, 1] ++ step (t ++ r) := by simp [step]
    rw [e1, e2, e3]
    exact dropLast_append_prefix _ _ _ (ih (List.prefix_append t r))
  | case4 x t h1 h2 h3 ih =>
    intro v ⟨r, hr⟩
    subst hr
    cases t with
    | nil =>
      have : step [x] = [x] := by rcases x with _ | _ | x <;> rfl
      rw [this]
      exact List.nil_prefix
    | cons y t' =>
      have g1 : ¬ (x = 0 ∧ y = 0) := fun h => h1 t' h.1 (by rw [h.2])
      have g2 : ¬ (x = 0 ∧ y = 1) := fun h => h2 t' h.1 (by rw [h.2])
      have g3 : ¬ (x = 1 ∧ y = 0) := fun h => h3 t' h.1 (by rw [h.2])
      simp only [List.cons_append]
      rw [step_cons_cons x y t' g1 g2 g3, step_cons_cons x y (t' ++ r) g1 g2 g3]
      have := ih (v := y :: (t' ++ r)) (by simp)
      exact dropLast_append_prefix [x] _ _ this
  | case5 => intro v _; simp [step]

/-- `step` préserve l'alphabet `{0, 1}`. -/
theorem step_binary : ∀ {u : List ℕ}, (∀ a ∈ u, a ≤ 1) → ∀ a ∈ step u, a ≤ 1 := by
  intro u
  induction u using step.induct with
  | case1 t ih =>
    intro h a ha
    rw [show step (0 :: 0 :: t) = [0, 0, 1, 0] ++ step t by simp [step]] at ha
    rcases List.mem_append.1 ha with h' | h'
    · simp at h'; omega
    · exact ih (fun c hc => h c (by simp [hc])) a h'
  | case2 t ih =>
    intro h a ha
    rw [show step (0 :: 1 :: t) = [1, 0, 0] ++ step t by simp [step]] at ha
    rcases List.mem_append.1 ha with h' | h'
    · simp at h'; omega
    · exact ih (fun c hc => h c (by simp [hc])) a h'
  | case3 t ih =>
    intro h a ha
    rw [show step (1 :: 0 :: t) = [0, 1, 1] ++ step t by simp [step]] at ha
    rcases List.mem_append.1 ha with h' | h'
    · simp at h'; omega
    · exact ih (fun c hc => h c (by simp [hc])) a h'
  | case4 x t h1 h2 h3 ih =>
    intro h a ha
    cases t with
    | nil =>
      have : step [x] = [x] := by rcases x with _ | _ | x <;> rfl
      rw [this] at ha; simp at ha; rw [ha]; exact h x (by simp)
    | cons y t' =>
      have g1 : ¬ (x = 0 ∧ y = 0) := fun h => h1 t' h.1 (by rw [h.2])
      have g2 : ¬ (x = 0 ∧ y = 1) := fun h => h2 t' h.1 (by rw [h.2])
      have g3 : ¬ (x = 1 ∧ y = 0) := fun h => h3 t' h.1 (by rw [h.2])
      rw [step_cons_cons x y t' g1 g2 g3] at ha
      rcases List.mem_cons.1 ha with h' | h'
      · subst h'; exact h a (by simp)
      · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) a h'
  | case5 => intro _ a ha; simp [step] at ha

/-- Chaque `0` (sauf un `0` final isolé) ajoute une lettre : `|u| + #0(u) ≤ |step u| + 1`. -/
theorem length_step : ∀ {u : List ℕ}, (∀ a ∈ u, a ≤ 1) →
    u.length + u.count 0 ≤ (step u).length + 1 := by
  intro u
  induction u using step.induct with
  | case1 t ih =>
    intro h; have := ih (fun b hb => h b (by simp [hb])); simp [step]; omega
  | case2 t ih =>
    intro h; have := ih (fun b hb => h b (by simp [hb])); simp [step]; omega
  | case3 t ih =>
    intro h; have := ih (fun b hb => h b (by simp [hb])); simp [step]; omega
  | case4 x t h1 h2 h3 ih =>
    intro h
    have hx : x ≤ 1 := h x (by simp)
    cases t with
    | nil =>
      have : step [x] = [x] := by rcases x with _ | _ | x <;> rfl
      rw [this]; rcases x with _ | _ | x <;> simp_all
    | cons y t' =>
      have hy : y ≤ 1 := h y (by simp)
      have g1 : ¬ (x = 0 ∧ y = 0) := fun h => h1 t' h.1 (by rw [h.2])
      have g2 : ¬ (x = 0 ∧ y = 1) := fun h => h2 t' h.1 (by rw [h.2])
      have g3 : ¬ (x = 1 ∧ y = 0) := fun h => h3 t' h.1 (by rw [h.2])
      have hx1 : x = 1 := by omega
      subst hx1
      rw [step_cons_cons 1 y t' g1 g2 g3]
      have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have hc : List.count 0 (1 :: y :: t') = List.count 0 (y :: t') := by simp
      rw [hc]
      simp only [List.length_cons] at this ⊢
      omega
  | case5 => intro _; simp [step]

theorem w_succ (k : ℕ) : w (k + 1) = step (w k) := by
  simp [w, Function.iterate_succ_apply']

theorem w_binary (k : ℕ) : ∀ a ∈ w k, a ≤ 1 := by
  induction k with
  | zero => intro a ha; simp [w] at ha; omega
  | succ k ih => rw [w_succ]; exact step_binary ih

/-- Préfixes emboîtés : `pre 0 = 00`, `pre (k+1) = (step (pre k)).dropLast`. -/
def pre : ℕ → List ℕ
  | 0 => [0, 0]
  | k + 1 => (step (pre k)).dropLast

theorem pre_prefix (k : ℕ) : pre k <+: w k ∧ pre k <+: w (k + 1) := by
  induction k with
  | zero => exact ⟨by simp [pre, w], ⟨[1, 0], by decide⟩⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [w_succ]; exact dropLast_step_prefix ih.1
    · rw [w_succ (k + 1)]; exact dropLast_step_prefix ih.2

theorem pre_binary (k : ℕ) : ∀ a ∈ pre k, a ≤ 1 :=
  fun a ha => w_binary k a ((pre_prefix k).1.subset ha)

theorem prefix_getElem? {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁[i]? = l₂[i]? := by
  obtain ⟨r, rfl⟩ := h
  rw [List.getElem?_append_left hi]

theorem pre_two : pre 2 = [0, 0, 1, 0] := by decide

theorem pre_length_succ (k : ℕ) : (pre k).length + (pre k).count 0 ≤ (pre (k + 1)).length + 2 := by
  have := length_step (pre_binary k)
  simp only [pre, List.length_dropLast]
  omega

theorem pre_head (k : ℕ) : [0, 0] <+: pre k := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    show [0, 0] <+: (step (pre k)).dropLast
    rw [← ht, show step ([0, 0] ++ t) = 0 :: 0 :: 1 :: 0 :: step t by simp [step]]
    rw [List.dropLast_cons_cons, List.dropLast_cons_cons]
    exact ⟨_, rfl⟩

theorem pre_le_succ (k : ℕ) : (pre k).length ≤ (pre (k + 1)).length := by
  have h1 := pre_length_succ k
  have h2 : 2 ≤ (pre k).count 0 := by
    have := (pre_head k).sublist.count_le 0
    simpa using this
  omega

theorem pre_mono {i k : ℕ} (h : i ≤ k) : pre i <+: pre k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih =>
    exact ih.trans (List.prefix_of_prefix_length_le (pre_prefix k).2 (pre_prefix (k + 1)).1
      (pre_le_succ k))

theorem pre_length (k : ℕ) : k + 2 ≤ (pre k).length := by
  induction k with
  | zero => simp [pre]
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> decide
    · have hc : 3 ≤ (pre k).count 0 := by
        have := (pre_mono hk).sublist.count_le 0
        rw [pre_two] at this; simpa using this
      have := pre_length_succ k
      omega

/-- Le point fixe : la `i`-ième lettre de `pre i`. -/
def xfix (i : ℕ) : ℕ := (pre i).getD i 0

theorem isFixedPoint_xfix : IsFixedPoint xfix := by
  intro i
  rw [Filter.eventually_atTop]
  refine ⟨i, fun k hk => ?_⟩
  have hi : i < (pre i).length := by have := pre_length i; omega
  have hk' : i < (pre k).length := by have := pre_length k; omega
  rw [← prefix_getElem? (pre_prefix k).1 hk', ← prefix_getElem? (pre_mono hk) hi]
  simp [xfix, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Chaque `0` de `u` produit au moins un demi `1` : `#0(u) ≤ 2·#1(step u) + 2`. -/
theorem count_one_step : ∀ {u : List ℕ}, (∀ a ∈ u, a ≤ 1) →
    u.count 0 ≤ 2 * (step u).count 1 + 2 := by
  intro u
  induction u using step.induct with
  | case1 t ih =>
    intro h; have := ih (fun b hb => h b (by simp [hb]))
    rw [show step (0 :: 0 :: t) = [0, 0, 1, 0] ++ step t by simp [step]]
    simp [List.count_cons]; omega
  | case2 t ih =>
    intro h; have := ih (fun b hb => h b (by simp [hb]))
    rw [show step (0 :: 1 :: t) = [1, 0, 0] ++ step t by simp [step]]
    simp [List.count_cons]; omega
  | case3 t ih =>
    intro h; have := ih (fun b hb => h b (by simp [hb]))
    rw [show step (1 :: 0 :: t) = [0, 1, 1] ++ step t by simp [step]]
    simp [List.count_cons]; omega
  | case4 x t h1 h2 h3 ih =>
    intro h
    have hx : x ≤ 1 := h x (by simp)
    cases t with
    | nil =>
      have : step [x] = [x] := by rcases x with _ | _ | x <;> rfl
      rw [this]; rcases x with _ | _ | x <;> simp_all
    | cons y t' =>
      have hy : y ≤ 1 := h y (by simp)
      have g1 : ¬ (x = 0 ∧ y = 0) := fun h => h1 t' h.1 (by rw [h.2])
      have g2 : ¬ (x = 0 ∧ y = 1) := fun h => h2 t' h.1 (by rw [h.2])
      have g3 : ¬ (x = 1 ∧ y = 0) := fun h => h3 t' h.1 (by rw [h.2])
      have hx1 : x = 1 := by omega
      subst hx1
      rw [step_cons_cons 1 y t' g1 g2 g3]
      have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have e1 : List.count 0 (1 :: y :: t') = List.count 0 (y :: t') := by simp
      have e2 : List.count 1 (1 :: step (y :: t')) = List.count 1 (step (y :: t')) + 1 := by simp
      rw [e1, e2]; omega
  | case5 => intro _; simp [step]

theorem count_dropLast (l : List ℕ) (a : ℕ) : l.count a ≤ l.dropLast.count a + 1 := by
  rcases List.eq_nil_or_concat l with h | ⟨L, b, rfl⟩
  · simp [h]
  · simp [List.count_append, List.count_singleton']; split_ifs <;> omega

theorem pre_count_mono {i k : ℕ} (h : i ≤ k) : (pre i).count 1 ≤ (pre k).count 1 :=
  (pre_mono h).sublist.count_le 1

theorem count_zero_add_one : ∀ (l : List ℕ), (∀ a ∈ l, a ≤ 1) →
    l.count 0 + l.count 1 = l.length
  | [], _ => by simp
  | a :: l, h => by
    have ih := count_zero_add_one l (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have ha : a ≤ 1 := h a (by simp)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;>
      simp [List.count_cons] <;> omega

theorem pre_count_one (k : ℕ) : k + 2 ≤ 4 * (pre (k + 1)).count 1 + 12 := by
  have hl := pre_length k
  have hsum := count_zero_add_one (pre k) (pre_binary k)
  have h1 := count_one_step (pre_binary k)
  have h2 := count_dropLast (step (pre k)) 1
  have h3 := pre_count_mono (Nat.le_succ k)
  simp only [pre] at h2 h3 ⊢
  omega

theorem xfix_eq {i k : ℕ} (hi : i < (pre k).length) : (pre k)[i]? = some (xfix i) := by
  have hii : i < (pre i).length := by have := pre_length i; omega
  rcases le_total i k with h | h
  · rw [← prefix_getElem? (pre_mono h) hii]
    simp [xfix, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hii]
  · rw [prefix_getElem? (pre_mono h) hi]
    simp [xfix, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hii]

/-- Le point fixe contient une infinité de `1`. -/
theorem xfix_ones_infinite : {i | xfix i = 1}.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  -- choisir k avec au moins N + 2 uns dans pre (k+1)
  obtain ⟨k, hk⟩ : ∃ k, N + 1 < (pre (k + 1)).count 1 :=
    ⟨4 * N + 20, by have := pre_count_one (4 * N + 20); omega⟩
  set l := pre (k + 1)
  have hsplit : l.count 1 = (l.take (N + 1)).count 1 + (l.drop (N + 1)).count 1 := by
    rw [← List.count_append, List.take_append_drop]
  have htake : (l.take (N + 1)).count 1 ≤ N + 1 :=
    (List.count_le_length).trans (by simp)
  have hpos : 0 < (l.drop (N + 1)).count 1 := by omega
  obtain ⟨j, hjlt, hj⟩ := List.getElem_of_mem (List.count_pos_iff.1 hpos)
  have hlen : N + 1 + j < l.length := by
    simp only [List.length_drop] at hjlt; omega
  refine ⟨N + 1 + j, ?_, by omega⟩
  have hx := xfix_eq (k := k + 1) hlen
  rw [List.getElem?_eq_getElem hlen] at hx
  have e : (l.drop (N + 1))[j]'hjlt = l[N + 1 + j]'hlen := by simp [List.getElem_drop]
  show xfix (N + 1 + j) = 1
  rw [← Option.some_inj.1 hx, ← e, hj]

/-- Si `x` contient une infinité de 1, alors `a x n ≥ n` pour `n ≥ 1`. -/
theorem le_a (x : ℕ → ℕ) (h : {i | x i = 1}.Infinite) (n : ℕ) (hn : 1 ≤ n) :
    n ≤ a x n := by
  unfold a
  have : n - 1 ≤ Nat.nth (fun i => x i = 1) (n - 1) :=
    Nat.le_nth (fun hf => absurd hf h)
  omega

/-- Moitié facile de la borne, pour le point fixe : si `m < 2`, alors `m - a(n)/n < 1`. -/
theorem xfix_upper_bound (m : ℝ) (hm : m < 2) (n : ℕ) (hn : 1 ≤ n) :
    m - (a xfix n : ℝ) / n < 1 := by
  have hle : (n : ℝ) ≤ a xfix n := by exact_mod_cast le_a xfix xfix_ones_infinite n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ (a xfix n : ℝ) / n := by rw [le_div_iff₀ hpos]; linarith
  linarith

/-! ## Borne a(n) ≤ 3n : certificat par automate fini

Un automate fini (190 états, construit par `scripts/refine_bin.py` avec k = 10) reconnaît un
langage clos par préfixe, stable par `step` (au sens : u reconnu ⇒ `(step u).dropLast` reconnu,
certifié par la relation de simulation `RR`), qui contient `00`, et dont tous les mots ont un
poids W = 3·#1 − longueur ≥ −2 (certifié par le potentiel `MP`). -/

-- Données générées par scripts/gen_lean_cert.py (automate k = 10, scripts/refine_bin.py)
def NS : ℕ := 190
def D0 : List ℕ := [69, 121, 190, 190, 76, 190, 31, 190, 14, 165, 56, 190, 190, 78, 190, 122, 190, 190, 95, 182, 190, 190, 76, 12, 190, 190, 190, 190, 13, 35, 147, 190, 190, 190, 190, 190, 190, 190, 190, 190, 190, 53, 35, 41, 41, 190, 190, 75, 67, 75, 9, 190, 190, 8, 23, 190, 112, 59, 53, 83, 190, 69, 79, 129, 190, 35, 76, 74, 75, 36, 190, 75, 31, 190, 8, 5, 190, 58, 37, 53, 190, 190, 12, 190, 82, 190, 190, 190, 75, 28, 160, 190, 12, 131, 190, 190, 73, 190, 190, 190, 107, 126, 32, 76, 190, 151, 163, 14, 39, 186, 75, 41, 135, 58, 190, 190, 57, 190, 190, 104, 190, 101, 190, 1, 190, 67, 190, 85, 174, 98, 117, 190, 190, 114, 190, 190, 190, 190, 190, 130, 169, 179, 104, 190, 190, 99, 10, 98, 108, 190, 45, 134, 99, 182, 31, 100, 190, 35, 190, 155, 190, 127, 90, 190, 161, 190, 190, 190, 5, 60, 156, 27, 168, 79, 96, 58, 184, 106, 190, 178, 190, 164, 121, 92, 190, 190, 5, 9, 97, 188]
def D1 : List ℕ := [190, 190, 42, 44, 87, 102, 72, 113, 55, 20, 190, 2, 190, 63, 128, 6, 33, 54, 29, 171, 3, 115, 190, 16, 21, 65, 183, 38, 132, 103, 145, 46, 146, 111, 49, 16, 189, 170, 143, 40, 87, 16, 42, 2, 190, 181, 94, 43, 22, 11, 11, 162, 103, 19, 103, 86, 159, 84, 46, 81, 30, 190, 103, 152, 120, 2, 2, 190, 173, 190, 25, 111, 42, 105, 190, 190, 91, 190, 190, 190, 124, 172, 24, 139, 18, 176, 50, 175, 52, 15, 70, 71, 70, 7, 52, 64, 26, 158, 93, 70, 140, 167, 190, 42, 138, 190, 16, 80, 190, 43, 48, 103, 190, 72, 34, 66, 190, 81, 47, 157, 62, 4, 144, 190, 187, 142, 116, 190, 190, 16, 190, 118, 180, 113, 51, 150, 77, 110, 88, 190, 133, 103, 2, 11, 68, 175, 109, 91, 190, 17, 190, 190, 154, 190, 190, 149, 84, 190, 136, 190, 148, 190, 175, 153, 24, 123, 177, 166, 34, 118, 190, 6, 113, 2, 89, 42, 190, 119, 19, 16, 125, 18, 185, 141, 89, 109, 137, 66, 190, 190]
def MP : List ℤ := [(0), (6), (9), (10), (4), (1), (6), (4), (1), (6), (3), (8), (-1), (0), (0), (4), (3), (7), (3), (4), (8), (4), (13), (8), (2), (6), (2), (5), (1), (5), (4), (5), (2), (5), (4), (4), (-2), (-2), (7), (1), (3), (6), (7), (7), (12), (1), (5), (5), (11), (6), (7), (1), (9), (2), (9), (3), (2), (1), (3), (0), (2), (0), (8), (2), (4), (8), (8), (6), (7), (-1), (4), (7), (7), (-1), (5), (4), (3), (4), (-1), (7), (3), (1), (0), (-1), (1), (-1), (5), (5), (12), (2), (2), (5), (3), (2), (7), (2), (0), (-2), (0), (3), (2), (1), (3), (7), (8), (1), (6), (1), (2), (6), (9), (7), (1), (5), (5), (6), (2), (-1), (3), (9), (6), (2), (3), (7), (5), (7), (0), (0), (2), (1), (0), (1), (3), (6), (-1), (0), (2), (7), (10), (1), (4), (6), (9), (9), (5), (6), (4), (3), (3), (5), (2), (0), (4), (7), (6), (3), (-1), (11), (0), (4), (1), (1), (3), (5), (2), (5), (5), (3), (2), (3), (0), (6), (3), (9), (1), (5), (1), (7), (4), (5), (5), (3), (3), (4), (0), (5), (5), (7), (-1), (0)]
def RR : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (2, 42, 1), (2, 175, 1), (3, 22, 1), (4, 89, 1), (6, 133, 1), (6, 171, 1), (7, 19, 1), (8, 32, 0), (9, 110, 0), (11, 2, 1), (13, 174, 0), (15, 140, 1), (16, 52, 1), (16, 62, 1), (16, 111, 1), (16, 141, 1), (17, 72, 1), (18, 42, 1), (18, 72, 1), (19, 53, 0), (20, 48, 1), (21, 2, 1), (23, 94, 0), (24, 11, 1), (24, 65, 1), (25, 66, 1), (25, 142, 1), (26, 181, 1), (27, 86, 0), (29, 42, 1), (30, 89, 1), (31, 47, 0), (31, 49, 0), (31, 68, 0), (31, 109, 0), (31, 143, 0), (33, 103, 1), (34, 50, 1), (35, 33, 0), (35, 71, 0), (35, 88, 0), (35, 94, 0), (36, 188, 0), (37, 151, 0), (38, 50, 1), (39, 174, 0), (40, 89, 1), (41, 71, 0), (42, 42, 1), (42, 72, 1), (43, 87, 1), (45, 172, 0), (46, 11, 1), (46, 43, 1), (46, 173, 1), (47, 4, 1), (48, 157, 1), (49, 11, 1), (50, 43, 1), (51, 89, 1), (52, 42, 1), (54, 42, 1), (55, 146, 1), (56, 57, 0), (57, 162, 0), (58, 68, 0), (58, 109, 0), (60, 174, 0), (62, 42, 1), (63, 89, 1), (64, 52, 1), (65, 2, 1), (66, 2, 1), (66, 42, 1), (67, 71, 0), (67, 88, 0), (68, 66, 1), (70, 115, 1), (70, 125, 1), (71, 103, 1), (72, 6, 1), (72, 113, 1), (75, 3, 0), (75, 33, 0), (75, 166, 0), (76, 33, 0), (76, 183, 0), (79, 71, 0), (80, 146, 1), (81, 53, 0), (82, 25, 0), (83, 108, 0), (84, 175, 1), (86, 109, 1), (87, 15, 1), (88, 2, 1), (89, 100, 0), (90, 180, 0), (91, 111, 1), (91, 141, 1), (92, 21, 0), (93, 178, 0), (94, 2, 1), (95, 94, 0), (96, 45, 0), (99, 180, 0), (102, 53, 0), (102, 163, 0), (102, 165, 0), (103, 42, 1), (103, 103, 1), (104, 25, 0), (105, 161, 0), (106, 33, 0), (107, 32, 0), (109, 4, 1), (110, 119, 1), (111, 42, 1), (113, 171, 1), (114, 86, 0), (115, 42, 1), (118, 121, 0), (119, 154, 1), (120, 103, 1), (121, 174, 0), (122, 124, 0), (123, 74, 0), (124, 109, 1), (125, 145, 1), (126, 151, 0), (127, 32, 0), (128, 56, 0), (129, 183, 0), (130, 87, 0), (132, 60, 0), (133, 19, 1), (134, 184, 0), (135, 130, 0), (136, 19, 1), (137, 177, 1), (138, 65, 1), (140, 53, 0), (141, 29, 1), (142, 175, 1), (143, 11, 1), (144, 187, 1), (145, 15, 1), (146, 121, 0), (147, 183, 0), (148, 74, 0), (149, 113, 1), (152, 15, 1), (153, 53, 0), (155, 172, 0), (156, 162, 0), (158, 53, 0), (162, 15, 1), (164, 49, 0), (166, 63, 1), (167, 13, 0), (168, 86, 0), (171, 19, 1), (172, 19, 1), (173, 2, 1), (175, 6, 1), (176, 56, 0), (177, 152, 1), (179, 120, 0), (180, 30, 1), (181, 113, 1), (183, 18, 1), (185, 121, 0), (186, 166, 0), (187, 43, 1), (188, 136, 0)]

def delta (q a : ℕ) : Option ℕ :=
  if a = 0 then (if D0.getD q NS < NS then some (D0.getD q NS) else none)
  else if a = 1 then (if D1.getD q NS < NS then some (D1.getD q NS) else none)
  else none

def run : ℕ → List ℕ → Option ℕ
  | q, [] => some q
  | q, a :: l => (delta q a).bind (fun q' => run q' l)

theorem run_append (q : ℕ) (u v : List ℕ) :
    run q (u ++ v) = (run q u).bind (fun q' => run q' v) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, run, ih, Option.bind_assoc]

theorem run_append_isSome {q : ℕ} {u v : List ℕ} (h : (run q (u ++ v)).isSome) :
    ∃ a, run q u = some a ∧ (run a v).isSome := by
  rw [run_append] at h
  cases hq : run q u with
  | none => rw [hq] at h; simp at h
  | some a => rw [hq] at h; exact ⟨a, rfl, by simpa using h⟩

theorem run_prefix_isSome {q : ℕ} {u v : List ℕ} (hp : u <+: v) (h : (run q v).isSome) :
    (run q u).isSome := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨a, ha, _⟩ := run_append_isSome h
  simp [ha]

theorem run_dropLast_append {q b : ℕ} {l s : List ℕ} (hl : run q l = some b)
    (hs : (run b s.dropLast).isSome) : (run q (l ++ s).dropLast).isSome := by
  by_cases h : s = []
  · subst h
    simp only [List.append_nil]
    exact run_prefix_isSome (List.dropLast_prefix l) (by simp [hl])
  · rw [List.dropLast_append_of_ne_nil h, run_append, hl]
    simpa using hs

def patOK (qi qo : ℕ) (p img : List ℕ) (f' : ℕ) : Bool :=
  match run qi p with
  | none => true
  | some a => match run qo img with
    | none => false
    | some b => RR.contains (a, b, f')

def ok11 (qi qo : ℕ) : Bool :=
  match run qi [1, 1] with
  | none => true
  | some _ => match delta qi 1, delta qo 1 with
    | some a, some b => RR.contains (a, b, 1)
    | _, _ => false

def stepOK (qi qo f : ℕ) : Bool :=
  (f == 1 || patOK qi qo [0, 0] [0, 0, 1, 0] 0) && (f == 1 || patOK qi qo [0, 1] [1, 0, 0] 0) &&
    patOK qi qo [1, 0] [0, 1, 1] 0 && ok11 qi qo

def checkR : Bool := RR.contains (0, 0, 0) && RR.all (fun t => stepOK t.1 t.2.1 t.2.2)

set_option maxRecDepth 100000 in
theorem checkR_eq : checkR = true := by decide +kernel

theorem start_mem : (0, 0, 0) ∈ RR := by
  have := checkR_eq; simp only [checkR, Bool.and_eq_true] at this; simpa using this.1

theorem stepOK_of_mem {qi qo f : ℕ} (h : (qi, qo, f) ∈ RR) : stepOK qi qo f = true := by
  have := checkR_eq
  simp only [checkR, Bool.and_eq_true, List.all_eq_true] at this
  exact this.2 _ h

theorem patOK_spec {qi qo f' a : ℕ} {p img : List ℕ} (h : patOK qi qo p img f' = true)
    (ha : run qi p = some a) : ∃ b, run qo img = some b ∧ (a, b, f') ∈ RR := by
  unfold patOK at h
  rw [ha] at h
  cases hb : run qo img with
  | none => rw [hb] at h; simp at h
  | some b => rw [hb] at h; exact ⟨b, rfl, by simpa using h⟩

theorem ok11_spec {qi qo : ℕ} (h : ok11 qi qo = true) (hr : (run qi [1, 1]).isSome) :
    ∃ a b, delta qi 1 = some a ∧ delta qo 1 = some b ∧ (a, b, 1) ∈ RR := by
  unfold ok11 at h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hr
  rw [hc] at h
  cases ha : delta qi 1 with
  | none => rw [ha] at h; simp at h
  | some a =>
    cases hb : delta qo 1 with
    | none => rw [ha, hb] at h; simp at h
    | some b => rw [ha, hb] at h; exact ⟨a, b, rfl, rfl, by simpa using h⟩

theorem step_ne_nil : ∀ {u : List ℕ}, u ≠ [] → step u ≠ [] := by
  intro u
  induction u using step.induct with
  | case1 t _ => intro _; simp [step]
  | case2 t _ => intro _; simp [step]
  | case3 t _ => intro _; simp [step]
  | case4 x t h1 h2 h3 _ =>
    intro _
    cases t with
    | nil => rcases x with _ | _ | x <;> simp [step]
    | cons y t' =>
      rcases x with _ | _ | x <;> rcases y with _ | _ | y <;> simp_all [step]
  | case5 => intro h; exact absurd rfl h

/-- Simulation : si `u` est reconnu depuis `qi` et `(qi, qo, f) ∈ RR`, alors
`(step u).dropLast` est reconnu depuis `qo`. -/
theorem sim : ∀ (u : List ℕ) (qi qo f : ℕ), (qi, qo, f) ∈ RR → (f = 1 → u.head? ≠ some 0) →
    (∀ a ∈ u, a ≤ 1) → (run qi u).isSome → (run qo (step u).dropLast).isSome := by
  intro u
  induction u using step.induct with
  | case1 t ih =>
    intro qi qo f hR hf hbin hrun
    have hf1 : (f == 1) = false := by
      cases h : (f == 1)
      · rfl
      · exact absurd rfl (hf (by simpa using h))
    have hok := stepOK_of_mem hR
    simp only [stepOK, hf1, Bool.false_or, Bool.and_eq_true] at hok
    obtain ⟨a, ha, hta⟩ := run_append_isSome (u := [0, 0]) (v := t) (by simpa using hrun)
    obtain ⟨b, hb, hab⟩ := patOK_spec hok.1.1.1 ha
    have := ih a b 0 hab (by simp) (fun c hc => hbin c (by simp [hc])) hta
    rw [show step (0 :: 0 :: t) = [0, 0, 1, 0] ++ step t by simp [step]]
    exact run_dropLast_append hb this
  | case2 t ih =>
    intro qi qo f hR hf hbin hrun
    have hf1 : (f == 1) = false := by
      cases h : (f == 1)
      · rfl
      · exact absurd rfl (hf (by simpa using h))
    have hok := stepOK_of_mem hR
    simp only [stepOK, hf1, Bool.false_or, Bool.and_eq_true] at hok
    obtain ⟨a, ha, hta⟩ := run_append_isSome (u := [0, 1]) (v := t) (by simpa using hrun)
    obtain ⟨b, hb, hab⟩ := patOK_spec hok.1.1.2 ha
    have := ih a b 0 hab (by simp) (fun c hc => hbin c (by simp [hc])) hta
    rw [show step (0 :: 1 :: t) = [1, 0, 0] ++ step t by simp [step]]
    exact run_dropLast_append hb this
  | case3 t ih =>
    intro qi qo f hR hf hbin hrun
    have hok := stepOK_of_mem hR
    simp only [stepOK, Bool.and_eq_true] at hok
    obtain ⟨a, ha, hta⟩ := run_append_isSome (u := [1, 0]) (v := t) (by simpa using hrun)
    obtain ⟨b, hb, hab⟩ := patOK_spec hok.1.2 ha
    have := ih a b 0 hab (by simp) (fun c hc => hbin c (by simp [hc])) hta
    rw [show step (1 :: 0 :: t) = [0, 1, 1] ++ step t by simp [step]]
    exact run_dropLast_append hb this
  | case4 x t h1 h2 h3 ih =>
    intro qi qo f hR hf hbin hrun
    cases t with
    | nil =>
      have : step [x] = [x] := by rcases x with _ | _ | x <;> rfl
      rw [this]; simp [run]
    | cons y t' =>
      have hx : x ≤ 1 := hbin x (by simp)
      have hy : y ≤ 1 := hbin y (by simp)
      have hx1 : x = 1 := by
        by_contra hne
        have hx0 : x = 0 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hy with hy0 | hy1
        · exact h1 t' hx0 (by rw [hy0])
        · exact h2 t' hx0 (by rw [hy1])
      subst hx1
      have hy1 : y = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hy with hy0 | hy1
        · exact absurd (by rw [hy0]) (h3 t' rfl)
        · exact hy1
      subst hy1
      have hok := stepOK_of_mem hR
      simp only [stepOK, Bool.and_eq_true] at hok
      have h11 : (run qi [1, 1]).isSome :=
        run_prefix_isSome (u := [1, 1]) (v := 1 :: 1 :: t') ⟨t', rfl⟩ hrun
      obtain ⟨a, b, ha, hb, hab⟩ := ok11_spec hok.2 h11
      have hrun' : (run a (1 :: t')).isSome := by
        simpa [run, ha] using hrun
      have := ih a b 1 hab (by simp) (fun c hc => hbin c (List.mem_cons_of_mem _ hc)) hrun'
      rw [step_cons_cons 1 1 t' (by omega) (by omega) (by omega)]
      rw [List.dropLast_cons_of_ne_nil (step_ne_nil (by simp))]
      simpa [run, hb] using this
  | case5 => intro qi qo f _ _ _ _; simp [step, run]

theorem pre_acc (k : ℕ) : (run 0 (pre k)).isSome := by
  induction k with
  | zero => decide
  | succ k ih => exact sim (pre k) 0 0 0 start_mem (by simp) (pre_binary k) ih

/-! ### Potentiel -/

def wt (a : ℕ) : ℤ := if a = 0 then -1 else 2

def Wt : List ℕ → ℤ
  | [] => 0
  | a :: l => wt a + Wt l

def checkM : Bool :=
  (MP.getD 0 0 == 0) && (List.range NS).all (fun q =>
    decide (-2 ≤ MP.getD q 0) && [0, 1].all (fun a => match delta q a with
      | none => true
      | some q' => decide (MP.getD q' 0 ≤ MP.getD q 0 + wt a)))

set_option maxRecDepth 100000 in
theorem checkM_eq : checkM = true := by decide +kernel

theorem delta_lt {q a r : ℕ} (h : delta q a = some r) : r < NS := by
  unfold delta at h
  split_ifs at h with h0 h1 h2 h3 <;> simp_all <;> omega

theorem delta_bin {q a r : ℕ} (h : delta q a = some r) : a = 0 ∨ a = 1 := by
  unfold delta at h
  split_ifs at h <;> simp_all

theorem check_at {q : ℕ} (hq : q < NS) :
    -2 ≤ MP.getD q 0 ∧ ∀ a r, delta q a = some r → MP.getD r 0 ≤ MP.getD q 0 + wt a := by
  have := checkM_eq
  simp only [checkM, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
  obtain ⟨h1, h2⟩ := this.2 q hq
  refine ⟨h1, fun a r hr => ?_⟩
  have := h2 a (by rcases delta_bin hr with rfl | rfl <;> simp)
  rw [hr] at this
  simpa using this

theorem pot : ∀ (p : List ℕ) (q q' : ℕ), q < NS → run q p = some q' →
    q' < NS ∧ MP.getD q' 0 ≤ MP.getD q 0 + Wt p := by
  intro p
  induction p with
  | nil => intro q q' hq h; simp [run] at h; subst h; simp [Wt, hq]
  | cons a p ih =>
    intro q q' hq h
    simp only [run] at h
    cases hd : delta q a with
    | none => rw [hd] at h; simp at h
    | some r =>
      rw [hd] at h
      simp only [Option.bind_some] at h
      have hr := delta_lt hd
      obtain ⟨h1, h2⟩ := ih r q' hr h
      have h3 := (check_at hq).2 a r hd
      refine ⟨h1, ?_⟩
      simp only [Wt]; linarith

theorem MP_zero : MP.getD 0 0 = 0 := by
  have := checkM_eq
  simp only [checkM, Bool.and_eq_true] at this
  simpa using this.1

theorem Wt_eq (p : List ℕ) (hb : ∀ a ∈ p, a ≤ 1) :
    Wt p = 3 * (p.count 1 : ℤ) - p.length := by
  induction p with
  | nil => simp [Wt]
  | cons a p ih =>
    have ha : a ≤ 1 := hb a (by simp)
    have := ih (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;>
      simp [Wt, wt, List.count_cons, this] <;> ring

/-- Tout préfixe d'un `pre k` a un poids W ≥ −2. -/
theorem W_pre {k : ℕ} {p : List ℕ} (hp : p <+: pre k) :
    -2 ≤ 3 * (p.count 1 : ℤ) - p.length := by
  have hb : ∀ a ∈ p, a ≤ 1 := fun a ha => pre_binary k a (hp.subset ha)
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 (run_prefix_isSome hp (pre_acc k))
  obtain ⟨h1, h2⟩ := pot p 0 q' (by decide) hq'
  have h3 := (check_at h1).1
  rw [MP_zero, Wt_eq p hb] at h2
  linarith

theorem count_xfix (k m : ℕ) (hm : m ≤ (pre k).length) :
    Nat.count (fun i => xfix i = 1) m = ((pre k).take m).count 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < (pre k).length := by omega
    rw [Nat.count_succ, ih (by omega), List.take_succ, List.count_append,
      List.getElem?_eq_getElem hm']
    have hx := xfix_eq (k := k) hm'
    rw [List.getElem?_eq_getElem hm'] at hx
    have hx' : (pre k)[m] = xfix m := Option.some_inj.1 hx
    simp [hx', List.count_singleton']

/-- **a(n) ≤ 3n** pour le point fixe. -/
theorem a_le_three_mul (n : ℕ) (hn : 1 ≤ n) : a xfix n ≤ 3 * n := by
  have hlen : 3 * n ≤ (pre (3 * n)).length := by have := pre_length (3 * n); omega
  have hW := W_pre (k := 3 * n) (List.take_prefix (3 * n) (pre (3 * n)))
  rw [List.length_take, Nat.min_eq_left hlen] at hW
  have hc : n ≤ ((pre (3 * n)).take (3 * n)).count 1 := by
    have : (3 * n : ℤ) - 2 ≤ 3 * ((((pre (3 * n)).take (3 * n)).count 1 : ℕ) : ℤ) := by
      push_cast at hW ⊢; linarith
    omega
  rw [← count_xfix (3 * n) (3 * n) hlen] at hc
  have := Nat.nth_lt_of_lt_count (p := fun i => xfix i = 1) (n := 3 * n) (k := n - 1) (by omega)
  unfold a
  omega

/-- L'autre borne de l'énoncé : pour tout m > 1 et n ≥ 1, −2 < m − a(n)/n. -/
theorem xfix_lower_bound (m : ℝ) (hm : 1 < m) (n : ℕ) (hn : 1 ≤ n) :
    -2 < m - (a xfix n : ℝ) / n := by
  have hle : (a xfix n : ℝ) ≤ 3 * n := by exact_mod_cast a_le_three_mul n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have : (a xfix n : ℝ) / n ≤ 3 := by rw [div_le_iff₀ hpos]; linarith
  linarith

end OMA.S_oeis_a289176


-- ===== TreeSeq.lean =====

/-!
# OEIS A289176 — suite des sommets d'un arbre dont la racine est son propre premier enfant

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Générations `gen k` : `gen 0 = [r]`, `gen (k+1) = (gen k).flatMap ch`. Si `ch r = r :: t0 :: t`,
chaque génération est un préfixe de la suivante ; on lit la suite σ des sommets, et le nombre
`c M` d'enfants des M premiers sommets. On obtient exactement les hypothèses K1 de
`Glue.limit_exists_fin` (enfants de σ M = σ sur l'intervalle [c M, c (M+1))). Rien de
combinatoire ici.
-/

namespace TreeSeq

open Finset

variable {S : Type*} (ch : S → List S) (r : S)

/-- Générations de l'arbre. -/
def gen : ℕ → List S
  | 0 => [r]
  | k + 1 => (gen k).flatMap ch

variable {ch r}

theorem gen_prefix (hr : ∃ t, ch r = r :: t) : ∀ k, gen ch r k <+: gen ch r (k + 1)
  | 0 => by
    obtain ⟨t, ht⟩ := hr
    exact ⟨t, by simp [gen, ht]⟩
  | k + 1 => by
    obtain ⟨u, hu⟩ := gen_prefix hr k
    show (gen ch r k).flatMap ch <+: (gen ch r (k + 1)).flatMap ch
    rw [← hu, List.flatMap_append]
    exact List.prefix_append _ _

theorem gen_mono (hr : ∃ t, ch r = r :: t) {i k : ℕ} (h : i ≤ k) : gen ch r i <+: gen ch r k := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (gen_prefix hr _)

theorem gen_head (hr : ∃ t, ch r = r :: t) : ∀ k, ∃ t, gen ch r k = r :: t
  | 0 => ⟨[], rfl⟩
  | k + 1 => by
    obtain ⟨t, ht⟩ := gen_head hr k
    obtain ⟨u, hu⟩ := hr
    exact ⟨u ++ t.flatMap ch, by simp [gen, ht, hu]⟩

theorem length_le_flatMap : ∀ L : List S, (∀ s ∈ L, ch s ≠ []) → L.length ≤ (L.flatMap ch).length
  | [], _ => by simp
  | s :: L, h => by
    have ih := length_le_flatMap L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hs : 1 ≤ (ch s).length := List.length_pos_iff.mpr (h s (by simp))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem gen_length (hr : ∃ t0 t, ch r = r :: t0 :: t)
    (hne : ∀ k, ∀ s ∈ gen ch r k, ch s ≠ []) : ∀ k, k + 1 ≤ (gen ch r k).length
  | 0 => by simp [gen]
  | k + 1 => by
    have ih := gen_length hr hne k
    obtain ⟨t0, t, ht⟩ := hr
    obtain ⟨L, hL⟩ := gen_head ⟨t0 :: t, ht⟩ k
    have hLne : ∀ s ∈ L, ch s ≠ [] := fun s hs => hne k s (by rw [hL]; simp [hs])
    have := length_le_flatMap L hLne
    show k + 2 ≤ ((gen ch r k).flatMap ch).length
    rw [hL] at ih ⊢
    simp only [List.flatMap_cons, ht, List.length_append, List.length_cons] at ih ⊢
    omega

/-- Le i-ième sommet. -/
def sig (ch' : S → List S) (r' : S) (i : ℕ) : S := (gen ch' r' i).getD i r'

theorem prefix_getElem? {l₁ l₂ : List S} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁[i]? = l₂[i]? := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left hi]

theorem gen_getElem? (hr : ∃ t0 t, ch r = r :: t0 :: t)
    (hne : ∀ k, ∀ s ∈ gen ch r k, ch s ≠ []) (k i : ℕ) (hi : i < (gen ch r k).length) :
    (gen ch r k)[i]? = some (sig ch r i) := by
  have hr' : ∃ t, ch r = r :: t := by obtain ⟨t0, t, ht⟩ := hr; exact ⟨t0 :: t, ht⟩
  have hii : i < (gen ch r i).length := by have := gen_length hr hne i; omega
  rw [prefix_getElem? (gen_mono hr' (le_max_left k i)) hi,
    ← prefix_getElem? (gen_mono hr' (le_max_right k i)) hii, sig, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hii]
  rfl

theorem sig_mem (hr : ∃ t0 t, ch r = r :: t0 :: t)
    (hne : ∀ k, ∀ s ∈ gen ch r k, ch s ≠ []) (i : ℕ) : sig ch r i ∈ gen ch r i := by
  have hii : i < (gen ch r i).length := by have := gen_length hr hne i; omega
  have := gen_getElem? hr hne i i hii
  exact List.mem_of_getElem? this

theorem sig_zero (hr : ∃ t0 t, ch r = r :: t0 :: t) : sig ch r 0 = r := rfl

/-- Nombre d'enfants des M premiers sommets. -/
def cnt (ch' : S → List S) (r' : S) (M : ℕ) : ℕ := ∑ i ∈ range M, (ch' (sig ch' r' i)).length

theorem flatMap_drop (L : List S) (hL : ∀ i < L.length, L[i]? = some (sig ch r i)) :
    ∀ M, M ≤ L.length → (L.flatMap ch).drop (cnt ch r M) = (L.drop M).flatMap ch
  | 0, _ => by simp [cnt]
  | M + 1, hM => by
    have ih := flatMap_drop L hL M (by omega)
    have hlt : M < L.length := by omega
    have hLM : L[M] = sig ch r M := by
      have := hL M hlt; rw [List.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
    have hd : L.drop M = sig ch r M :: L.drop (M + 1) := by
      rw [List.drop_eq_getElem_cons hlt, hLM]
    have hc : cnt ch r (M + 1) = cnt ch r M + (ch (sig ch r M)).length := by
      simp [cnt, sum_range_succ]
    rw [hc, ← List.drop_drop, ih, hd, List.flatMap_cons, List.drop_left]

/-- **K1** : les enfants de σ M sont σ (c M), …, σ (c (M+1) − 1). -/
theorem ch_sig (hr : ∃ t0 t, ch r = r :: t0 :: t)
    (hne : ∀ k, ∀ s ∈ gen ch r k, ch s ≠ []) (M : ℕ) :
    ch (sig ch r M) = (List.range' (cnt ch r M) (ch (sig ch r M)).length).map (sig ch r) := by
  have hML : M < (gen ch r M).length := by have := gen_length hr hne M; omega
  set L := gen ch r M
  have hL : ∀ i < L.length, L[i]? = some (sig ch r i) := gen_getElem? hr hne M
  have hd := flatMap_drop L hL M hML.le
  rw [List.drop_eq_getElem_cons hML] at hd
  have hLM : L[M] = sig ch r M := by
    have := hL M hML; rw [List.getElem?_eq_getElem hML] at this; exact Option.some.inj this
  rw [hLM, List.flatMap_cons] at hd
  apply List.ext_getElem?
  intro j
  by_cases hj : j < (ch (sig ch r M)).length
  · have e1 : (L.flatMap ch)[cnt ch r M + j]? = (ch (sig ch r M))[j]? := by
      rw [← List.getElem?_drop, hd, List.getElem?_append_left hj]
    have hsome : cnt ch r M + j < (L.flatMap ch).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem hj] at e1
      cases e1
    have e2 : (L.flatMap ch)[cnt ch r M + j]? = some (sig ch r (cnt ch r M + j)) :=
      gen_getElem? hr hne (M + 1) _ hsome
    rw [← e1, e2, List.getElem?_map, List.getElem?_range' hj]
    simp
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- **Faits de K1 sur c.** -/
theorem cnt_props (hr : ∃ t0 t, ch r = r :: t0 :: t)
    (hne : ∀ k, ∀ s ∈ gen ch r k, ch s ≠ []) (h3 : ∀ k, ∀ s ∈ gen ch r k, (ch s).length ≤ 3) :
    cnt ch r 0 = 0 ∧ StrictMono (cnt ch r) ∧ (∀ m, cnt ch r (m + 1) ≤ cnt ch r m + 3) ∧
      (∀ m, 1 ≤ m → m + 1 ≤ cnt ch r m) := by
  have hc : ∀ m, cnt ch r (m + 1) = cnt ch r m + (ch (sig ch r m)).length := fun m => by
    simp [cnt, sum_range_succ]
  have h1 : ∀ m, 1 ≤ (ch (sig ch r m)).length := fun m =>
    List.length_pos_iff.mpr (hne m _ (sig_mem hr hne m))
  refine ⟨by simp [cnt], strictMono_nat_of_lt_succ (fun m => by rw [hc]; have := h1 m; omega),
    fun m => by rw [hc]; have := h3 m _ (sig_mem hr hne m); omega, ?_⟩
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · obtain ⟨t0, t, ht⟩ := hr
      simp [cnt, sig_zero ⟨t0, t, ht⟩, ht]
    · rw [hc]; have := ih hm0; have := h1 m; omega

/-- La même chose en multiensembles, forme attendue par `Glue`. -/
theorem ch_sig_multiset (hr : ∃ t0 t, ch r = r :: t0 :: t)
    (hne : ∀ k, ∀ s ∈ gen ch r k, ch s ≠ []) (M : ℕ) :
    ((ch (sig ch r M) : List S) : Multiset S) =
      (Ico (cnt ch r M) (cnt ch r (M + 1))).val.map (sig ch r) := by
  have hc : cnt ch r (M + 1) = cnt ch r M + (ch (sig ch r M)).length := by
    simp [cnt, sum_range_succ]
  rw [Nat.Ico_eq_range', hc, Nat.add_sub_cancel_left]
  conv_lhs => rw [ch_sig hr hne M]
  rfl

theorem len_take_flatMap (L : List S) (hL : ∀ i < L.length, L[i]? = some (sig ch r i)) :
    ∀ M, M ≤ L.length → ((L.take M).flatMap ch).length = cnt ch r M
  | 0, _ => by simp [cnt]
  | M + 1, hM => by
    have ih := len_take_flatMap L hL M (by omega)
    rw [List.take_add_one, hL M (by omega), List.flatMap_append, List.length_append, ih]
    simp [cnt, Finset.sum_range_succ]

/-- La génération k a `c^[k] 1` sommets. -/
theorem gen_len_iter (hr : ∃ t0 t, ch r = r :: t0 :: t)
    (hne : ∀ k, ∀ s ∈ gen ch r k, ch s ≠ []) : ∀ k, (gen ch r k).length = (cnt ch r)^[k] 1
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', ← gen_len_iter hr hne k]
    have h := len_take_flatMap (gen ch r k) (gen_getElem? hr hne k) _ le_rfl
    rw [List.take_length] at h
    exact h

theorem mem_gen_of_lt (hr : ∃ t0 t, ch r = r :: t0 :: t)
    (hne : ∀ k, ∀ s ∈ gen ch r k, ch s ≠ []) (k i : ℕ) (hi : i < (cnt ch r)^[k] 1) :
    sig ch r i ∈ gen ch r k := by
  rw [← gen_len_iter hr hne k] at hi
  exact List.mem_of_getElem? (gen_getElem? hr hne k i hi)

end TreeSeq


-- ===== Blocks.lean =====

/-!
# OEIS A289176 — blocs et lecture de `step`

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Définition de `step` recopiée à l'identique de l'énoncé du site.
-/

namespace OMA.S_oeis_a289176


/-- Les blocs de la lecture gauche-droite de `step` : A = 00, B = 01, C = 10, et `O x` pour une
lettre recopiée seule (D = `O 1`, un 1 isolé). -/
inductive Tok
  | A | B | C | O (x : ℕ)
  deriving DecidableEq, Repr

/-- Lecture d'un mot en blocs, selon la même récursion que `step`. -/
def toks : List ℕ → List Tok
  | 0 :: 0 :: t => .A :: toks t
  | 0 :: 1 :: t => .B :: toks t
  | 1 :: 0 :: t => .C :: toks t
  | x :: t => .O x :: toks t
  | [] => []

/-- Image d'un bloc. -/
def sigma : Tok → List ℕ
  | .A => [0, 0, 1, 0]
  | .B => [1, 0, 0]
  | .C => [0, 1, 1]
  | .O x => [x]

/-- Mot d'origine d'un bloc. -/
def word : Tok → List ℕ
  | .A => [0, 0]
  | .B => [0, 1]
  | .C => [1, 0]
  | .O x => [x]

/-- `step` est la concaténation des images des blocs. -/
theorem step_eq_flatMap : ∀ u : List ℕ, step u = (toks u).flatMap sigma := by
  intro u
  induction u using step.induct with
  | case1 t ih => simp [step, toks, sigma, ih]
  | case2 t ih => simp [step, toks, sigma, ih]
  | case3 t ih => simp [step, toks, sigma, ih]
  | case4 x t h1 h2 h3 ih =>
    have hs : step (x :: t) = x :: step t := by
      rcases x with _ | _ | x <;> cases t with
      | nil => rfl
      | cons y t' =>
        first
        | rfl
        | (rcases y with _ | _ | y <;> simp_all [step])
    have ht : toks (x :: t) = .O x :: toks t := by
      rcases x with _ | _ | x <;> cases t with
      | nil => rfl
      | cons y t' =>
        first
        | rfl
        | (rcases y with _ | _ | y <;> simp_all [toks])
    rw [hs, ht, ih]; simp [sigma]
  | case5 => simp [step, toks]

/-- La lecture en blocs reconstitue le mot. -/
theorem flatMap_word : ∀ u : List ℕ, (toks u).flatMap word = u := by
  intro u
  induction u using step.induct with
  | case1 t ih => simp [toks, word, ih]
  | case2 t ih => simp [toks, word, ih]
  | case3 t ih => simp [toks, word, ih]
  | case4 x t h1 h2 h3 ih =>
    have ht : toks (x :: t) = .O x :: toks t := by
      rcases x with _ | _ | x <;> cases t with
      | nil => rfl
      | cons y t' =>
        first
        | rfl
        | (rcases y with _ | _ | y <;> simp_all [toks])
    rw [ht]; simp [word, ih]
  | case5 => simp [toks]

/-- Cœur du lemme U, au niveau des lettres : une plage de q ≥ 1 uns suivie d'un 0, lue depuis
une frontière de bloc, donne q − 1 blocs D puis un bloc C. -/
theorem toks_ones_zero (w : List ℕ) : ∀ q : ℕ,
    toks (List.replicate (q + 1) 1 ++ 0 :: w) = List.replicate q (Tok.O 1) ++ Tok.C :: toks w
  | 0 => by simp [toks]
  | q + 1 => by
    have e : List.replicate (q + 1 + 1) 1 ++ 0 :: w = 1 :: (List.replicate (q + 1) 1 ++ 0 :: w) := by
      simp [List.replicate_succ]
    have e2 : List.replicate (q + 1) 1 ++ 0 :: w = 1 :: (List.replicate q 1 ++ 0 :: w) := by
      simp [List.replicate_succ]
    have step1 : toks (1 :: 1 :: (List.replicate q 1 ++ 0 :: w)) =
        Tok.O 1 :: toks (1 :: (List.replicate q 1 ++ 0 :: w)) := by
      simp [toks]
    rw [e, e2, step1, ← e2, toks_ones_zero w q]
    simp [List.replicate_succ]

/-- Lecture d'une concaténation : si u se lit en blocs « complets » (sa lecture ne se termine pas
par une lettre isolée qui pourrait s'apparier), la lecture de u ++ v est celle de u suivie de
celle de v. On l'énonce pour u = mot d'une liste de blocs A, B, C. -/
theorem toks_append_word : ∀ (ts : List Tok), (∀ t ∈ ts, t = .A ∨ t = .B ∨ t = .C) →
    ∀ v : List ℕ, toks (ts.flatMap word ++ v) = ts ++ toks v := by
  intro ts
  induction ts with
  | nil => intro _ v; simp
  | cons t ts ih =>
    intro h v
    have ht := h t (by simp)
    have hrest := ih (fun s hs => h s (by simp [hs]))
    rcases ht with rfl | rfl | rfl <;> simp [word, toks, hrest v]

/-! ## Lemme S au niveau des lettres -/

/-- Mot d'une chaîne : chaque entrée r donne le bloc C suivi de r blocs D, soit 1 0 1^r. -/
def chainW : List ℕ → List ℕ
  | [] => []
  | r :: rs => 1 :: 0 :: (List.replicate r 1 ++ chainW rs)

/-- Image d'une chaîne : chaque bloc « 1 0 » devient « 0 1 1 », les 1 isolés sont recopiés. -/
def chainImg : List ℕ → List ℕ
  | [] => []
  | r :: rs => 0 :: 1 :: 1 :: (List.replicate r 1 ++ chainImg rs)

theorem step_one_one (t : List ℕ) : step (1 :: 1 :: t) = 1 :: step (1 :: t) := by
  simp [step]

theorem step_one_zero (t : List ℕ) : step (1 :: 0 :: t) = [0, 1, 1] ++ step t := by
  simp [step]

/-- Une plage de 1 suivie d'un 1 est recopiée. -/
theorem step_ones (w : List ℕ) (hw : w.head? = some 1) : ∀ q : ℕ,
    step (List.replicate q 1 ++ w) = List.replicate q 1 ++ step w
  | 0 => by simp
  | q + 1 => by
    obtain ⟨w', rfl⟩ : ∃ w', w = 1 :: w' := by
      cases w with
      | nil => simp at hw
      | cons a w' => simp at hw; exact ⟨w', by rw [hw]⟩
    have e : List.replicate (q + 1) 1 ++ 1 :: w' = 1 :: (List.replicate q 1 ++ 1 :: w') := by
      simp [List.replicate_succ]
    rw [e]
    have e2 : ∃ t, List.replicate q 1 ++ 1 :: w' = 1 :: t := by
      cases q with
      | zero => exact ⟨w', rfl⟩
      | succ q => exact ⟨List.replicate q 1 ++ 1 :: w', by simp [List.replicate_succ]⟩
    obtain ⟨t, ht⟩ := e2
    rw [ht, step_one_one, ← ht, step_ones (1 :: w') (by simp) q]
    simp [List.replicate_succ]

/-- Image d'une chaîne terminée par une plage vide. -/
theorem step_chain (v : List ℕ) : ∀ rs : List ℕ,
    step (chainW (rs ++ [0]) ++ v) = chainImg (rs ++ [0]) ++ step v
  | [] => by simp [chainW, chainImg, step_one_zero]
  | r :: rs => by
    have hc : (chainW (rs ++ [0]) ++ v).head? = some 1 := by
      cases rs <;> simp [chainW]
    have e : chainW (r :: rs ++ [0]) ++ v = 1 :: 0 :: (List.replicate r 1 ++ (chainW (rs ++ [0]) ++ v)) := by
      simp [chainW]
    rw [e, step_one_zero, step_ones _ hc, step_chain v rs]
    simp [chainImg]

/-- **Lemme S (lettres)** : tête 1^q suivie d'une chaîne. -/
theorem step_head_chain (q : ℕ) (rs v : List ℕ) :
    step (List.replicate q 1 ++ chainW (rs ++ [0]) ++ v) =
      List.replicate q 1 ++ chainImg (rs ++ [0]) ++ step v := by
  have hc : (chainW (rs ++ [0]) ++ v).head? = some 1 := by
    cases rs <;> simp [chainW]
  rw [List.append_assoc, step_ones _ hc, step_chain]
  simp

/-- Relecture en blocs de l'image : D^q, puis C, puis D^(r+1) C pour chaque plage r, puis la fin. -/
theorem toks_head_chainImg (v : List ℕ) : ∀ (rs : List ℕ) (q : ℕ),
    toks (List.replicate (q + 1) 1 ++ chainImg (rs ++ [0]) ++ v) =
      List.replicate q (Tok.O 1) ++ Tok.C ::
        (rs.flatMap (fun r => List.replicate (r + 1) (Tok.O 1) ++ [Tok.C]) ++ toks (1 :: 1 :: v))
  | [], q => by
    have e : List.replicate (q + 1) 1 ++ chainImg ([] ++ [0]) ++ v =
        List.replicate (q + 1) 1 ++ 0 :: (1 :: 1 :: v) := by
      simp [chainImg]
    rw [e, toks_ones_zero]
    simp
  | r :: rs, q => by
    have e : List.replicate (q + 1) 1 ++ chainImg (r :: rs ++ [0]) ++ v =
        List.replicate (q + 1) 1 ++ 0 :: (List.replicate (r + 1 + 1) 1 ++ chainImg (rs ++ [0]) ++ v) := by
      simp [chainImg, List.replicate_succ]
    rw [e, toks_ones_zero, toks_head_chainImg v rs (r + 1)]
    simp

/-! ## Lemme R (recharges) au niveau des lettres -/

theorem step_zero_one (t : List ℕ) : step (0 :: 1 :: t) = [1, 0, 0] ++ step t := by
  simp [step]

/-- Recharge, p = 0 : un bloc B suivi directement d'une chaîne. -/
theorem step_B_chain (rs v : List ℕ) :
    step (0 :: 1 :: (chainW (rs ++ [0]) ++ v)) = [1, 0, 0] ++ chainImg (rs ++ [0]) ++ step v := by
  rw [step_zero_one, step_chain]; simp

/-- Relecture de la recharge p = 0 : C, A, puis D^(r+1) C … (r = plage de gauche). -/
theorem toks_recharge0 (r : ℕ) (rs v : List ℕ) :
    toks ([1, 0, 0] ++ chainImg (r :: rs ++ [0]) ++ v) =
      Tok.C :: Tok.A :: (List.replicate (r + 1) (Tok.O 1) ++ Tok.C ::
        (rs.flatMap (fun r => List.replicate (r + 1) (Tok.O 1) ++ [Tok.C]) ++ toks (1 :: 1 :: v))) := by
  have e : [1, 0, 0] ++ chainImg (r :: rs ++ [0]) ++ v =
      1 :: 0 :: 0 :: 0 :: (List.replicate (r + 1 + 1) 1 ++ chainImg (rs ++ [0]) ++ v) := by
    simp [chainImg, List.replicate_succ]
  rw [e]
  have u : ∀ X : List ℕ, toks (1 :: 0 :: 0 :: 0 :: X) = Tok.C :: Tok.A :: toks X := by
    intro X; simp [toks]
  rw [u, toks_head_chainImg v rs (r + 1)]

/-- Recharge, p = 1 : un bloc B, un D, puis une chaîne. -/
theorem step_B_D_chain (rs v : List ℕ) :
    step (0 :: 1 :: 1 :: (chainW (rs ++ [0]) ++ v)) = [1, 0, 0, 1] ++ chainImg (rs ++ [0]) ++ step v := by
  have hc : (chainW (rs ++ [0]) ++ v).head? = some 1 := by
    cases rs <;> simp [chainW]
  rw [step_zero_one]
  have h1 := step_ones _ hc 1
  simp only [List.replicate, List.cons_append, List.nil_append] at h1
  rw [h1, step_chain]; simp

/-- Relecture de la recharge p = 1 : C, B, B, puis D^r C … (r = plage de gauche). -/
theorem toks_recharge1 (r : ℕ) (rs v : List ℕ) :
    toks ([1, 0, 0, 1] ++ chainImg (r :: rs ++ [0]) ++ v) =
      Tok.C :: Tok.B :: Tok.B :: (List.replicate r (Tok.O 1) ++ Tok.C ::
        (rs.flatMap (fun r => List.replicate (r + 1) (Tok.O 1) ++ [Tok.C]) ++ toks (1 :: 1 :: v))) := by
  have e : [1, 0, 0, 1] ++ chainImg (r :: rs ++ [0]) ++ v =
      1 :: 0 :: 0 :: 1 :: 0 :: 1 :: (List.replicate (r + 1) 1 ++ chainImg (rs ++ [0]) ++ v) := by
    simp [chainImg, List.replicate_succ]
  rw [e]
  have u : ∀ X : List ℕ, toks (1 :: 0 :: 0 :: 1 :: 0 :: 1 :: X) = Tok.C :: Tok.B :: Tok.B :: toks X := by
    intro X; simp [toks]
  rw [u, toks_head_chainImg v rs r]

/-! ## Transducteur Θ (lecture des blocs de σ(T))

Position k ∈ {0, 1} dans σ(t) : 0 = phase B (l'image commence sur un début de bloc),
1 = phase M (sa première lettre a été consommée par le bloc précédent). -/

/-- Première lettre de σ t. -/
def fl : Tok → ℕ
  | .A => 0
  | .B => 1
  | .C => 0
  | .O x => x

/-- Un pas de Θ : bloc t lu depuis la position k de σ t, lettre suivante f.
Renvoie (blocs produits, position de départ dans σ du bloc suivant). -/
def th : Tok → ℕ → ℕ → List Tok × ℕ
  | .A, 0, _ => ([.A, .C], 0)
  | .A, _, f => ([.B, if f = 0 then .A else .B], 1)
  | .B, 0, f => ([.C, if f = 0 then .A else .B], 1)
  | .B, _, _ => ([.A], 0)
  | .C, 0, f => ([.B, if f = 0 then .C else .O 1], if f = 0 then 1 else 0)
  | .C, _, f => ([.O 1, if f = 0 then .C else .O 1], if f = 0 then 1 else 0)
  | .O _, 0, f => ([if f = 0 then .C else .O 1], if f = 0 then 1 else 0)
  | .O _, _, _ => ([], 0)

/-- Blocs admissibles : A, B, C et D = `O 1`. -/
def Good : Tok → Prop
  | .O x => x = 1
  | _ => True

theorem th_snd_le (t : Tok) (k f : ℕ) : (th t k f).2 ≤ 1 := by
  rcases t with _ | _ | _ | x <;> rcases k with _ | k <;> simp [th] <;> split_ifs <;> simp

/-- **Pas de Θ** : lecture de σ t (depuis la position k) suivie d'un mot commençant par f. -/
theorem th_spec (t : Tok) (ht : Good t) (k : ℕ) (hk : k ≤ 1) (f : ℕ) (hf : f ≤ 1)
    (m : List ℕ) : toks ((sigma t).drop k ++ f :: m) =
      (th t k f).1 ++ toks ((f :: m).drop (th t k f).2) := by
  have hk' : k = 0 ∨ k = 1 := by omega
  have hf' : f = 0 ∨ f = 1 := by omega
  rcases t with _ | _ | _ | x
  all_goals
    rcases hk' with rfl | rfl <;> rcases hf' with rfl | rfl
  all_goals
    first
    | (simp only [Good] at ht; subst ht)
    | skip
  all_goals rfl

/-- Lecture de Θ sur une liste de blocs, la lettre suivante étant f. -/
def thetaL : ℕ → List Tok → ℕ → List Tok × ℕ
  | k, [], _ => ([], k)
  | k, [t], f => th t k f
  | k, t :: t' :: ts, f =>
    ((th t k (fl t')).1 ++ (thetaL (th t k (fl t')).2 (t' :: ts) f).1,
      (thetaL (th t k (fl t')).2 (t' :: ts) f).2)

theorem sigma_ne_nil (t : Tok) : sigma t ≠ [] := by
  rcases t with _ | _ | _ | x <;> simp [sigma]

theorem sigma_head (t : Tok) : ∃ r, sigma t = fl t :: r := by
  rcases t with _ | _ | _ | x <;> simp [sigma, fl]

theorem fl_le (t : Tok) (ht : Good t) : fl t ≤ 1 := by
  rcases t with _ | _ | _ | x <;> simp_all [fl, Good]

theorem sigma_length_pos (t : Tok) : 1 ≤ (sigma t).length := by
  rcases t with _ | _ | _ | x <;> simp [sigma]

/-- **Θ lit σ(ts)** : pour une liste non vide de blocs admissibles, lue depuis la position
k ≤ 1, suivie d'un mot commençant par f. -/
theorem toks_theta : ∀ (ts : List Tok), ts ≠ [] → (∀ t ∈ ts, Good t) →
    ∀ (k : ℕ), k ≤ 1 → ∀ (f : ℕ), f ≤ 1 → ∀ (m : List ℕ),
    toks ((ts.flatMap sigma).drop k ++ f :: m) =
      (thetaL k ts f).1 ++ toks ((f :: m).drop (thetaL k ts f).2)
  | [], h, _, _, _, _, _, _ => absurd rfl h
  | [t], _, hg, k, hk, f, hf, m => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, thetaL]
    exact th_spec t (hg t (by simp)) k hk f hf m
  | t :: t' :: ts, _, hg, k, hk, f, hf, m => by
    obtain ⟨r, hr⟩ := sigma_head t'
    have hlen : k ≤ (sigma t).length := le_trans hk (sigma_length_pos t)
    have e1 : ((t :: t' :: ts).flatMap sigma).drop k ++ f :: m =
        (sigma t).drop k ++ (fl t' :: (r ++ (ts.flatMap sigma ++ f :: m))) := by
      simp only [List.flatMap_cons]
      rw [List.drop_append_of_le_length hlen, hr]
      simp
    rw [e1, th_spec t (hg t (by simp)) k hk (fl t') (fl_le t' (hg t' (by simp)))]
    have hk2 := th_snd_le t k (fl t')
    have ih := toks_theta (t' :: ts) (by simp) (fun s hs => hg s (by simp_all))
      (th t k (fl t')).2 hk2 f hf m
    have e2 : (fl t' :: (r ++ (ts.flatMap sigma ++ f :: m))).drop (th t k (fl t')).2 =
        ((t' :: ts).flatMap sigma).drop (th t k (fl t')).2 ++ f :: m := by
      have hc : fl t' :: (r ++ (ts.flatMap sigma ++ f :: m)) =
          (fl t' :: r) ++ (ts.flatMap sigma ++ f :: m) := rfl
      have hl : (th t k (fl t')).2 ≤ (fl t' :: r).length := by simp; omega
      rw [hc, List.drop_append_of_le_length hl, List.flatMap_cons, hr,
        List.drop_append_of_le_length hl, List.append_assoc]
    rw [e2, ih]
    simp [thetaL]

/-! ## Unités et image d'une unité -/

/-- Position d'entrée dans σ du premier bloc d'une unité : 1 si elle commence par A (phase M),
2 si elle commence par B (le C initial « 10 » de σ(B) = 100 appartient à la voisine de gauche). -/
def entry : List Tok → ℕ
  | .A :: _ => 1
  | _ => 2

/-- Lecture de Θ sur une unité depuis sa position d'entrée, la lettre suivante étant f. -/
def imgT (u : List Tok) (f : ℕ) : List Tok × ℕ :=
  match u with
  | .B :: t :: r => ((if fl t = 0 then .A else .B) :: (thetaL 1 (t :: r) f).1,
      (thetaL 1 (t :: r) f).2)
  | _ => thetaL 1 u f

/-- Une unité : blocs admissibles, commence par A ou B, au moins deux blocs, finit par C. -/
structure IsUnit (u : List Tok) : Prop where
  good : ∀ t ∈ u, Good t
  head : u.head? = some .A ∨ u.head? = some .B
  len : 2 ≤ u.length
  last : u.getLast? = some .C

theorem thetaL_snd_last_C (f : ℕ) : ∀ (ts : List Tok) (k : ℕ), ts.getLast? = some .C →
    (thetaL k ts f).2 = if f = 0 then 1 else 0
  | [], _, h => by cases h
  | [t], k, h => by
    rw [List.getLast?_singleton] at h
    cases h
    rcases k with _ | k <;> simp [thetaL, th]
  | t :: t' :: ts, k, h => by
    have h' : (t' :: ts).getLast? = some .C := by
      rw [List.getLast?_cons_cons] at h; exact h
    simp only [thetaL]
    exact thetaL_snd_last_C f (t' :: ts) _ h'

theorem imgT_snd (u : List Tok) (hu : IsUnit u) (f : ℕ) :
    (imgT u f).2 = if f = 0 then 1 else 0 := by
  rcases u with _ | ⟨t, _ | ⟨t', r⟩⟩
  · exact absurd hu.len (by simp)
  · exact absurd hu.len (by simp)
  · have hl : (t' :: r).getLast? = some .C := by
      have := hu.last; rw [List.getLast?_cons_cons] at this; exact this
    rcases t with _ | _ | _ | x
    · simp only [imgT]; exact thetaL_snd_last_C f _ 1 hu.last
    · simp only [imgT]; exact thetaL_snd_last_C f _ 1 hl
    · simp only [imgT]; exact thetaL_snd_last_C f _ 1 hu.last
    · simp only [imgT]; exact thetaL_snd_last_C f _ 1 hu.last

/-- **Lecture d'une unité** depuis sa position d'entrée. -/
theorem imgT_spec (u : List Tok) (hu : IsUnit u) (f : ℕ) (hf : f ≤ 1) (m : List ℕ) :
    toks ((u.flatMap sigma).drop (entry u) ++ f :: m) =
      (imgT u f).1 ++ toks ((f :: m).drop (imgT u f).2) := by
  rcases u with _ | ⟨t, _ | ⟨t', r⟩⟩
  · exact absurd hu.len (by simp)
  · exact absurd hu.len (by simp)
  · have hg := hu.good
    rcases hu.head with h | h <;> simp at h <;> subst h
    · -- A : position 1, lecture directe
      have e : entry (Tok.A :: t' :: r) = 1 := rfl
      rw [e]
      exact toks_theta (Tok.A :: t' :: r) (by simp) hg 1 le_rfl f hf m
    · -- B : position 2 de σ(B) = 100, il reste « 0 » puis σ(t')
      obtain ⟨r', hr'⟩ := sigma_head t'
      have hB : sigma Tok.B = [1, 0, 0] := rfl
      have e : ((Tok.B :: t' :: r).flatMap sigma).drop (entry (Tok.B :: t' :: r)) ++ f :: m =
          0 :: fl t' :: (r' ++ (r.flatMap sigma ++ f :: m)) := by
        simp only [List.flatMap_cons, hB, hr']
        show List.drop 2 _ ++ _ = _
        simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
          List.append_assoc]
      rw [e]
      have hft : fl t' ≤ 1 := fl_le t' (hg t' (by simp))
      have e2 : toks (0 :: fl t' :: (r' ++ (r.flatMap sigma ++ f :: m))) =
          (if fl t' = 0 then Tok.A else Tok.B) :: toks (r' ++ (r.flatMap sigma ++ f :: m)) := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hft with h0 | h0 <;> simp only [h0] <;> rfl
      rw [e2]
      have e3 : r' ++ (r.flatMap sigma ++ f :: m) = ((t' :: r).flatMap sigma).drop 1 ++ f :: m := by
        rw [List.flatMap_cons, hr', List.cons_append, List.drop_one, List.tail_cons,
          List.append_assoc]
      rw [e3, toks_theta (t' :: r) (by simp) (fun s hs => hg s (List.mem_cons_of_mem _ hs)) 1 le_rfl
        f hf m]
      simp [imgT]

theorem sigma_flatMap_head (v : List Tok) (t : Tok) (hv : v.head? = some t) :
    ∃ r, v.flatMap sigma = fl t :: r := by
  rcases v with _ | ⟨t0, v⟩
  · simp at hv
  · simp at hv; subst hv
    obtain ⟨r, hr⟩ := sigma_head t0
    exact ⟨r ++ v.flatMap sigma, by simp [hr]⟩

/-- Image d'une unité u dont la suivante commence par le bloc n : lecture de Θ, plus le C initial
de la suivante si celle-ci commence par B. -/
def img (u : List Tok) (n : Tok) : List Tok :=
  (imgT u (fl n)).1 ++ (if n = .B then [.C] else [])

theorem entry_le (u : List Tok) (hu : IsUnit u) : entry u ≤ (u.flatMap sigma).length := by
  rcases u with _ | ⟨t, u⟩
  · exact absurd hu.len (by simp)
  · rcases hu.head with h | h <;> simp at h <;> subst h <;> simp [entry, sigma]

/-- **Passage d'une unité à la suivante.** -/
theorem unit_step (u v : List Tok) (hu : IsUnit u) (hv : IsUnit v) (m : List ℕ) :
    toks (((u ++ v).flatMap sigma).drop (entry u) ++ m) =
      img u (v.head?.getD .A) ++ toks ((v.flatMap sigma).drop (entry v) ++ m) := by
  rw [List.flatMap_append, List.drop_append_of_le_length (entry_le u hu), List.append_assoc]
  rcases hv.head with h | h
  · -- la suivante commence par A : σ(A) = 0010
    obtain ⟨r, hr⟩ := sigma_flatMap_head v .A h
    have hr0 : v.flatMap sigma = 0 :: r := hr
    rw [hr0, List.cons_append, imgT_spec u hu 0 (by norm_num) (r ++ m), imgT_snd u hu]
    rcases v with _ | ⟨t, v⟩
    · cases h
    · simp at h; subst h
      simp [img, fl, entry]
  · -- la suivante commence par B : σ(B) = 100, le C initial va à u
    obtain ⟨r, hr⟩ := sigma_flatMap_head v .B h
    have hr0 : v.flatMap sigma = 1 :: r := hr
    rw [hr0, List.cons_append, imgT_spec u hu 1 (by norm_num) (r ++ m), imgT_snd u hu]
    rcases v with _ | ⟨t, v⟩
    · cases h
    · simp at h; subst h
      have hr2 : r = 0 :: 0 :: v.flatMap sigma := by
        have : (1 :: 0 :: 0 :: v.flatMap sigma : List ℕ) = 1 :: r := hr0
        simp at this; exact this.symm
      subst hr2
      have hB : sigma Tok.B = [1, 0, 0] := rfl
      simp only [img, fl, entry, List.flatMap_cons, hB, if_neg (show (1:ℕ) ≠ 0 by norm_num),
        if_pos rfl, List.append_assoc, List.drop_zero, List.singleton_append, List.cons_append]
      rfl

/-! ## Suites d'unités -/

/-- Images successives d'une suite d'unités u₁ … u_k suivie de l'unité v. -/
def imgs : List (List Tok) → List Tok → List Tok
  | [], _ => []
  | [u], v => img u (v.head?.getD .A)
  | u :: u' :: r, v => img u (u'.head?.getD .A) ++ imgs (u' :: r) v

/-- **Version liste de `unit_step`.** -/
theorem units_step (v : List Tok) (hv : IsUnit v) : ∀ (us : List (List Tok)) (u : List Tok),
    (∀ w ∈ u :: us, IsUnit w) → ∀ m : List ℕ,
    toks ((((u :: us).flatten ++ v).flatMap sigma).drop (entry u) ++ m) =
      imgs (u :: us) v ++ toks ((v.flatMap sigma).drop (entry v) ++ m)
  | [], u, h, m => by
    simpa [imgs] using unit_step u v (h u (by simp)) hv m
  | u' :: r, u, h, m => by
    have hu := h u (by simp)
    have hu' := h u' (by simp)
    have ih := units_step v hv r u' (fun w hw => h w (List.mem_cons_of_mem _ hw)) m
    have e1 : ((u :: u' :: r).flatten ++ v).flatMap sigma =
        (u ++ u').flatMap sigma ++ (r.flatten ++ v).flatMap sigma := by
      simp [List.flatMap_append, List.append_assoc]
    have e2 : ((u' :: r).flatten ++ v).flatMap sigma =
        u'.flatMap sigma ++ (r.flatten ++ v).flatMap sigma := by
      simp [List.flatMap_append, List.append_assoc]
    have hle : entry u ≤ ((u ++ u').flatMap sigma).length := by
      rw [List.flatMap_append, List.length_append]; have := entry_le u hu; omega
    rw [e2, List.drop_append_of_le_length (entry_le u' hu'), List.append_assoc] at ih
    rw [e1, List.drop_append_of_le_length hle, List.append_assoc,
      unit_step u u' hu hu' ((r.flatten ++ v).flatMap sigma ++ m), ih]
    simp only [imgs, List.append_assoc]

/-! ## Découpage en unités -/

def isAB : Tok → Bool
  | .A => true
  | .B => true
  | _ => false

def headAB : List Tok → Bool
  | t :: _ => isAB t
  | [] => false

/-- Ajout d'un bloc en tête d'un découpage : on coupe si t n'est pas A/B et le morceau suivant
commence par A/B. -/
def consU (t : Tok) : List (List Tok) → List (List Tok)
  | [] => [[t]]
  | p :: ps => if !isAB t && headAB p then [t] :: p :: ps else (t :: p) :: ps

/-- Découpage en unités : on coupe avant chaque A/B qui suit un bloc C/D. -/
def units (w : List Tok) : List (List Tok) := w.foldr consU []

theorem units_cons (t : Tok) (w : List Tok) : units (t :: w) = consU t (units w) := rfl

theorem flatten_consU (t : Tok) (ps : List (List Tok)) :
    (consU t ps).flatten = t :: ps.flatten := by
  rcases ps with _ | ⟨p, ps⟩
  · rfl
  · simp only [consU]; split <;> simp

theorem units_flatten : ∀ w : List Tok, (units w).flatten = w
  | [] => rfl
  | t :: w => by rw [units_cons, flatten_consU, units_flatten w]

theorem units_cons_shape (t : Tok) (w : List Tok) :
    ∃ p ps, units (t :: w) = (t :: p) :: ps := by
  rw [units_cons]
  rcases units w with _ | ⟨q, qs⟩
  · exact ⟨[], [], rfl⟩
  · simp only [consU]; split
    · exact ⟨[], q :: qs, rfl⟩
    · exact ⟨q, qs, rfl⟩

theorem consU_append (t : Tok) (p : List Tok) (ps X : List (List Tok)) :
    consU t (p :: (ps ++ X)) = consU t (p :: ps) ++ X := by
  simp only [consU]; split <;> simp

/-- **Découpage d'une concaténation.** -/
theorem units_append (w' : List Tok) (hw' : headAB w' = true) :
    ∀ (w : List Tok), w ≠ [] → (∀ t ∈ w.getLast?, isAB t = false) →
    units (w ++ w') = units w ++ units w'
  | [], h, _ => absurd rfl h
  | [t], _, hl => by
    rcases w' with _ | ⟨t', w'⟩
    · simp [headAB] at hw'
    · obtain ⟨p, ps, hp⟩ := units_cons_shape t' w'
      simp only [headAB] at hw'
      have ht : isAB t = false := hl t (by simp)
      rw [List.singleton_append, units_cons, hp]
      simp [consU, ht, headAB, hw', units, List.foldr]
  | t :: t2 :: w, _, hl => by
    have ih := units_append w' hw' (t2 :: w) (by simp) (by simpa using hl)
    obtain ⟨p, ps, hp⟩ := units_cons_shape t2 w
    rw [List.cons_append, units_cons, ih, units_cons (t := t), hp, List.cons_append,
      consU_append]

/-! ## Mots bien formés : leurs morceaux sont des unités -/

/-- Un D (bloc `O _`) n'est jamais suivi d'un A/B. -/
def okPair : Tok → Tok → Bool
  | .O _, .A => false
  | .O _, .B => false
  | _, _ => true

structure Wf (w : List Tok) : Prop where
  good : ∀ t ∈ w, Good t
  last : w.getLast? = some .C
  chain : w.IsChain (fun a b => okPair a b = true)

theorem units_wf : ∀ w : List Tok, Wf w →
    (∀ p ∈ units w, (∀ t ∈ p, Good t) ∧ p.getLast? = some .C) ∧
    (∀ p ∈ (units w).tail, headAB p = true)
  | [], _ => by simp [units]
  | [t], hw => by
    have hl : t = .C := by simpa using hw.last
    subst hl
    refine ⟨?_, by simp [units, consU]⟩
    intro p hp
    simp [units, consU] at hp; subst hp
    exact ⟨fun t ht => hw.good t ht, rfl⟩
  | t :: t' :: w, hw => by
    have hw1 : Wf (t' :: w) :=
      ⟨fun s hs => hw.good s (List.mem_cons_of_mem _ hs),
       by simpa [List.getLast?_cons_cons] using hw.last, hw.chain.tail⟩
    obtain ⟨ih1, ih2⟩ := units_wf (t' :: w) hw1
    obtain ⟨p, ps, hp⟩ := units_cons_shape t' w
    have hpair : okPair t t' = true := hw.chain.rel
    have hgt : Good t := hw.good t (by simp)
    rw [hp] at ih1 ih2
    rw [units_cons, hp]
    simp only [consU]
    split
    · rename_i hc
      have htC : t = .C := by
        cases t <;> cases t' <;> simp_all [isAB, headAB, okPair, Good]
      subst htC
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨by simpa using hgt, rfl⟩
        · exact ih1 q hq
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.2
        · exact ih2 q hq
    · refine ⟨?_, ih2⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨g1, l1⟩ := ih1 (t' :: p) (by simp)
        refine ⟨?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact hgt
          · exact g1 s hs
        · simpa [List.getLast?_cons_cons] using l1
      · exact ih1 q (List.mem_cons_of_mem _ hq)

theorem units_isUnit (w : List Tok) (hw : Wf w) (hh : headAB w = true) :
    ∀ p ∈ units w, IsUnit p := by
  obtain ⟨h1, h2⟩ := units_wf w hw
  intro p hp
  obtain ⟨hg, hl⟩ := h1 p hp
  have hab : headAB p = true := by
    rcases w with _ | ⟨t, w⟩
    · simp [headAB] at hh
    · obtain ⟨q, qs, hq⟩ := units_cons_shape t w
      rw [hq] at hp h2
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa [headAB] using hh
      · exact h2 p hp
  rcases p with _ | ⟨t, p⟩
  · simp [headAB] at hab
  · refine ⟨hg, ?_, ?_, hl⟩
    · cases t <;> simp_all [headAB, isAB]
    · rcases p with _ | ⟨t2, p⟩
      · simp at hl; subst hl; simp [headAB, isAB] at hab
      · simp

/-! ## L'image d'une unité est bien formée (Proposition 1, découpage) -/

def isO : Tok → Bool
  | .O _ => true
  | _ => false

theorem okPair_of_not_O (x y : Tok) (h : isO x = false) : okPair x y = true := by
  cases x <;> cases y <;> simp_all [isO, okPair]

theorem okPair_of_not_AB (x y : Tok) (h : isAB y = false) : okPair x y = true := by
  cases x <;> cases y <;> simp_all [isAB, okPair]

theorem th_good (t : Tok) (k f : ℕ) (hf : f ≤ 1) : ∀ x ∈ (th t k f).1, Good x := by
  have hf' : f = 0 ∨ f = 1 := by omega
  rcases t with _ | _ | _ | x <;> rcases k with _ | k <;> rcases hf' with rfl | rfl <;>
    simp [th, Good]

theorem th_chain (t : Tok) (k f : ℕ) (hf : f ≤ 1) :
    (th t k f).1.IsChain (fun a b => okPair a b = true) := by
  have hf' : f = 0 ∨ f = 1 := by omega
  rcases t with _ | _ | _ | x <;> rcases k with _ | k <;> rcases hf' with rfl | rfl <;>
    simp [th, okPair]

theorem th_last_O (t : Tok) (k f : ℕ) (hf : f ≤ 1) (x : Tok) (hx : x ∈ (th t k f).1.getLast?)
    (ho : isO x = true) : f = 1 ∧ (th t k f).2 = 0 := by
  have hf' : f = 0 ∨ f = 1 := by omega
  rcases t with _ | _ | _ | y <;> rcases k with _ | k <;> rcases hf' with rfl | rfl <;>
    simp [th] at hx <;> subst hx <;> simp_all [isO, th]

theorem th_head_k0 (t : Tok) (ht : Good t) (h1 : fl t = 1) (g : ℕ) (hg : g ≤ 1) :
    ∃ z r, (th t 0 g).1 = z :: r ∧ isAB z = false := by
  have hg' : g = 0 ∨ g = 1 := by omega
  rcases t with _ | _ | _ | y <;> simp [fl] at h1
  · rcases hg' with rfl | rfl <;> simp [th, isAB]
  · subst h1; rcases hg' with rfl | rfl <;> simp [th, isAB]

theorem thetaL_cons (t : Tok) (ts : List Tok) (k f : ℕ) (hf : f ≤ 1) (hg : ∀ s ∈ ts, Good s) :
    ∃ g, g ≤ 1 ∧ ∃ rest, (thetaL k (t :: ts) f).1 = (th t k g).1 ++ rest := by
  rcases ts with _ | ⟨t', ts⟩
  · exact ⟨f, hf, [], by simp [thetaL]⟩
  · exact ⟨fl t', fl_le t' (hg t' (by simp)), _, rfl⟩

theorem thetaL_good (f : ℕ) (hf : f ≤ 1) : ∀ (ts : List Tok) (k : ℕ), (∀ t ∈ ts, Good t) →
    ∀ x ∈ (thetaL k ts f).1, Good x
  | [], _, _ => by simp [thetaL]
  | [t], k, _ => by simpa [thetaL] using th_good t k f hf
  | t :: t' :: ts, k, hg => by
    intro x hx
    simp only [thetaL, List.mem_append] at hx
    rcases hx with hx | hx
    · exact th_good t k (fl t') (fl_le t' (hg t' (by simp))) x hx
    · exact thetaL_good f hf (t' :: ts) _ (fun s hs => hg s (List.mem_cons_of_mem _ hs)) x hx

theorem thetaL_chain (f : ℕ) (hf : f ≤ 1) : ∀ (ts : List Tok) (k : ℕ), (∀ t ∈ ts, Good t) →
    (thetaL k ts f).1.IsChain (fun a b => okPair a b = true)
  | [], k, _ => by simp [thetaL]
  | [t], k, _ => by simpa [thetaL] using th_chain t k f hf
  | t :: t' :: ts, k, hg => by
    have hgt' := hg t' (by simp)
    have hft' := fl_le t' hgt'
    have ih := thetaL_chain f hf (t' :: ts) (th t k (fl t')).2
      (fun s hs => hg s (List.mem_cons_of_mem _ hs))
    simp only [thetaL]
    rw [List.isChain_append]
    refine ⟨th_chain t k (fl t') hft', ih, ?_⟩
    intro x hx y hy
    cases hxo : isO x
    · exact okPair_of_not_O x y hxo
    · obtain ⟨h1, h2⟩ := th_last_O t k (fl t') hft' x hx hxo
      obtain ⟨g, hg1, rest, hr⟩ := thetaL_cons t' ts (th t k (fl t')).2 f hf
        (fun s hs => hg s (by simp [hs]))
      obtain ⟨z, r, hz, hzab⟩ := th_head_k0 t' hgt' h1 g hg1
      rw [hr, h2, hz] at hy
      simp at hy; subst hy
      exact okPair_of_not_AB x _ hzab

theorem thetaL_last_C : ∀ (ts : List Tok) (k : ℕ), ts.getLast? = some .C →
    (thetaL k ts 0).1.getLast? = some .C
  | [], _, h => by simp at h
  | [t], k, h => by
    simp at h; subst h; rcases k with _ | k <;> simp [thetaL, th]
  | t :: t' :: ts, k, h => by
    have ih := thetaL_last_C (t' :: ts) (th t k (fl t')).2
      (by simpa [List.getLast?_cons_cons] using h)
    simp only [thetaL]; simp [List.getLast?_append, ih]

theorem unit_head (u : List Tok) (hu : IsUnit u) :
    ∃ t0 t1 r, u = t0 :: t1 :: r ∧ (t0 = .A ∨ t0 = .B) := by
  rcases u with _ | ⟨t0, _ | ⟨t1, r⟩⟩
  · exact absurd hu.len (by simp)
  · exact absurd hu.len (by simp)
  · refine ⟨t0, t1, r, rfl, ?_⟩
    rcases hu.head with h | h <;> simp at h <;> simp [h]

theorem img_headAB (u : List Tok) (hu : IsUnit u) (n : Tok) : headAB (img u n) = true := by
  obtain ⟨t0, t1, r, rfl, h0 | h0⟩ := unit_head u hu <;> subst h0
  · simp [img, imgT, thetaL, th, headAB, isAB]
  · simp only [img, imgT]; split <;> simp [headAB, isAB]

/-- **L'image d'une unité est bien formée** (n = premier bloc de l'unité suivante). -/
theorem img_wf (u : List Tok) (hu : IsUnit u) (n : Tok) (hn : n = .A ∨ n = .B) :
    Wf (img u n) := by
  obtain ⟨t0, t1, r, rfl, h0⟩ := unit_head u hu
  have hfn : fl n ≤ 1 := by rcases hn with rfl | rfl <;> simp [fl]
  have hg := hu.good
  have hlast := hu.last
  -- forme de (imgT u (fl n)).1 : thetaL, éventuellement précédé d'un A/B
  have key : ∀ f ≤ 1, (∀ x ∈ (imgT (t0 :: t1 :: r) f).1, Good x) ∧
      (imgT (t0 :: t1 :: r) f).1.IsChain (fun a b => okPair a b = true) ∧
      (f = 0 → (imgT (t0 :: t1 :: r) f).1.getLast? = some .C) := by
    intro f hf
    rcases h0 with rfl | rfl
    · simp only [imgT]
      exact ⟨thetaL_good f hf _ 1 hg, thetaL_chain f hf _ 1 hg,
        fun h => by subst h; exact thetaL_last_C _ 1 hlast⟩
    · simp only [imgT]
      have hg' : ∀ s ∈ t1 :: r, Good s := fun s hs => hg s (List.mem_cons_of_mem _ hs)
      have hl' : (t1 :: r).getLast? = some .C := by
        simpa [List.getLast?_cons_cons] using hlast
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · split <;> simp [Good]
        · exact thetaL_good f hf _ 1 hg' x hx
      · rw [List.isChain_cons]
        refine ⟨fun y _ => okPair_of_not_O _ y (by split <;> simp [isO]),
          thetaL_chain f hf _ 1 hg'⟩
      · intro h; subst h
        have := thetaL_last_C _ 1 hl'
        rw [List.getLast?_cons, this]; rfl
  obtain ⟨k1, k2, k3⟩ := key (fl n) hfn
  rcases hn with rfl | rfl
  · simp only [img, fl, if_neg (show Tok.A ≠ Tok.B by decide), List.append_nil]
    exact ⟨k1, k3 rfl, k2⟩
  · simp only [img, if_pos rfl]
    refine ⟨?_, by simp, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact k1 x hx
      · simp at hx; subst hx; trivial
    · rw [List.isChain_append]
      refine ⟨k2, by simp, ?_⟩
      intro x _ y hy
      simp at hy; subst hy
      cases x <;> simp [okPair]

/-- Enfants d'une unité : découpage en unités de son image. -/
def kids (u : List Tok) (n : Tok) : List (List Tok) := units (img u n)

theorem kids_isUnit (u : List Tok) (hu : IsUnit u) (n : Tok) (hn : n = .A ∨ n = .B) :
    ∀ p ∈ kids u n, IsUnit p :=
  units_isUnit _ (img_wf u hu n hn) (img_headAB u hu n)

theorem kids_flatten (u : List Tok) (n : Tok) : (kids u n).flatten = img u n :=
  units_flatten _

/-! ## Enfants d'une suite d'unités -/

def kidsL : List (List Tok) → List Tok → List (List Tok)
  | [], _ => []
  | [u], v => kids u (v.head?.getD .A)
  | u :: u' :: r, v => kids u (u'.head?.getD .A) ++ kidsL (u' :: r) v

theorem unit_headD (u : List Tok) (hu : IsUnit u) :
    u.head?.getD .A = .A ∨ u.head?.getD .A = .B := by
  obtain ⟨t0, t1, r, rfl, h0⟩ := unit_head u hu
  simpa using h0

theorem headAB_append (X Y : List Tok) (hX : X ≠ []) : headAB (X ++ Y) = headAB X := by
  rcases X with _ | ⟨t, X⟩
  · exact absurd rfl hX
  · rfl

theorem headAB_ne_nil (X : List Tok) (h : headAB X = true) : X ≠ [] := by
  rintro rfl; simp [headAB] at h

/-- **Les images d'une suite d'unités se découpent en la suite de leurs enfants.** -/
theorem imgs_units (v : List Tok) (hv : IsUnit v) : ∀ (us : List (List Tok)) (u : List Tok),
    (∀ w ∈ u :: us, IsUnit w) →
    units (imgs (u :: us) v) = kidsL (u :: us) v ∧ headAB (imgs (u :: us) v) = true
  | [], u, h => ⟨rfl, img_headAB u (h u (by simp)) _⟩
  | u' :: r, u, h => by
    have hu := h u (by simp)
    have hu' := h u' (by simp)
    obtain ⟨ih1, ih2⟩ := imgs_units v hv r u' (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hn := unit_headD u' hu'
    have hw := img_wf u hu _ hn
    have hne := headAB_ne_nil _ (img_headAB u hu (u'.head?.getD .A))
    have e : imgs (u :: u' :: r) v = img u (u'.head?.getD .A) ++ imgs (u' :: r) v := rfl
    rw [e, units_append _ ih2 _ hne (by intro t ht; rw [hw.last] at ht; cases ht; rfl), ih1,
      headAB_append _ _ hne]
    exact ⟨rfl, img_headAB u hu _⟩

/-! ## Unités maximales et contextes droits -/

/-- Pas de montée « C/D puis A/B » entre deux blocs consécutifs. -/
def noRise (a b : Tok) : Bool := isAB a || !isAB b

theorem units_noRise : ∀ (w : List Tok), ∀ p ∈ units w, p.IsChain (fun a b => noRise a b = true)
  | [] => by simp [units]
  | t :: w => by
    have ih := units_noRise w
    rw [units_cons]
    rcases hw : units w with _ | ⟨p, ps⟩
    · simp [consU]
    · rw [hw] at ih
      simp only [consU]
      split
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · exact ih q hq
      · rename_i hc
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [List.isChain_cons]
          refine ⟨?_, ih p (by simp)⟩
          intro y hy
          rcases p with _ | ⟨y', p⟩
          · simp at hy
          · simp at hy; subst hy
            cases t <;> cases y' <;> simp_all [noRise, isAB, headAB]
        · exact ih q (List.mem_cons_of_mem _ hq)

/-- Longueur de la plage de D en tête. -/
def dRun : List Tok → ℕ
  | .O _ :: r => dRun r + 1
  | _ => 0

theorem dRun_replicate (Z : List Tok) : ∀ j, dRun (List.replicate j (.O 1) ++ .C :: Z) = j
  | 0 => rfl
  | j + 1 => by
    show dRun (.O 1 :: (List.replicate j (.O 1) ++ .C :: Z)) = j + 1
    simp only [dRun, dRun_replicate Z j]

theorem dRun_append (Y : List Tok) : ∀ l : List Tok, (∃ t ∈ l, isO t = false) →
    dRun (l ++ Y) = dRun l
  | [], h => by simp at h
  | t :: l, h => by
    cases t with
    | O x =>
      have h' : ∃ t ∈ l, isO t = false := by
        obtain ⟨s, hs, hs'⟩ := h
        rcases List.mem_cons.mp hs with rfl | hs
        · simp [isO] at hs'
        · exact ⟨s, hs, hs'⟩
      simp only [List.cons_append, dRun, dRun_append Y l h']
    | A => rfl
    | B => rfl
    | C => rfl

/-- Contexte droit fourni par une unité v : ses deux premiers blocs, et la plage de D qui suit
son B initial si v commence par B D. -/
def ctx (v : List Tok) : List Tok × ℕ :=
  match v with
  | .B :: .O x :: r => ([.B, .O x], dRun (.O x :: r))
  | _ => (v.take 2, 0)

/-- Contexte du dernier enfant en fonction du contexte du parent (`next_R` des scripts). -/
def nextCtx : List Tok × ℕ → List Tok × ℕ
  | ([.A, .A], _) => ([.B, .A], 0)
  | ([.A, .C], _) => ([.B, .A], 0)
  | ([.A, _], _) => ([.B, .B], 0)
  | ([.B, .A], _) => ([.A, .B], 0)
  | ([.B, .B], _) => ([.B, .A], 0)
  | ([.B, .C], _) => ([.A, .O 1], 0)
  | ([.B, .O _], 1) => ([.B, .B], 0)
  | ([.B, .O _], 2) => ([.B, .C], 0)
  | ([.B, .O _], q) => ([.B, .O 1], q - 2)
  | c => c

theorem ctx_append (P Y : List Tok) (h2 : 2 ≤ P.length) (hC : ∃ t ∈ P.tail, isO t = false) :
    ctx (P ++ Y) = ctx P := by
  rcases P with _ | ⟨t0, _ | ⟨t1, r⟩⟩
  · simp at h2
  · simp at h2
  · simp only [List.tail_cons] at hC
    cases t0 <;> cases t1 <;> simp [ctx, List.take] <;> exact dRun_append Y _ hC

/-- Une plage D^(j+1) puis C, lue en phase B. -/
theorem thetaL_D0 (r : List Tok) (f : ℕ) : ∀ j,
    (thetaL 0 (List.replicate (j + 1) (.O 1) ++ .C :: r) f).1 =
      List.replicate j (.O 1) ++ .C :: (thetaL 1 (.C :: r) f).1
  | 0 => by simp [thetaL, th, fl]
  | j + 1 => by
    have ih := thetaL_D0 r f j
    show (thetaL 0 (.O 1 :: (List.replicate (j + 1) (.O 1) ++ .C :: r)) f).1 = _
    have e : List.replicate (j + 1) (Tok.O 1) ++ Tok.C :: r =
        .O 1 :: (List.replicate j (.O 1) ++ .C :: r) := rfl
    rw [e] at ih ⊢
    simp only [thetaL, th, fl, if_neg (show (1 : ℕ) ≠ 0 by norm_num)]
    rw [ih]; rfl

/-- Après un D, une unité maximale n'a plus que des C/D : D^(j+1) C … -/
theorem drun_split : ∀ (r : List Tok) (x : ℕ), (∀ t ∈ .O x :: r, Good t) →
    (Tok.O x :: r).IsChain (fun a b => noRise a b = true) → (Tok.O x :: r).getLast? = some .C →
    ∃ j r', Tok.O x :: r = List.replicate (j + 1) (.O 1) ++ .C :: r'
  | [], x, _, _, hl => by simp at hl
  | t :: r, x, hg, hc, hl => by
    have hx : x = 1 := hg (.O x) (by simp)
    subst hx
    have hpair : noRise (.O 1) t = true := hc.rel
    have hgt : Good t := hg t (by simp)
    cases t with
    | A => simp [noRise, isAB] at hpair
    | B => simp [noRise, isAB] at hpair
    | C => exact ⟨0, r, rfl⟩
    | O y =>
      obtain ⟨j, r', h⟩ := drun_split r y (fun s hs => hg s (List.mem_cons_of_mem _ hs)) hc.tail
        (by simpa [List.getLast?_cons_cons] using hl)
      exact ⟨j + 1, r', by rw [List.replicate_succ, List.cons_append, ← h]⟩

/-- **Contexte de l'image** : le contexte fourni par l'image d'une unité maximale v est
`nextCtx (ctx v)` (indépendamment du bloc n qui suit v). -/
theorem ctx_img (v : List Tok) (hv : IsUnit v) (hnr : v.IsChain (fun a b => noRise a b = true))
    (n : Tok) : ctx (img v n) = nextCtx (ctx v) := by
  obtain ⟨t0, t1, r, rfl, h0⟩ := unit_head v hv
  have hg1 : Good t1 := hv.good t1 (by simp)
  rcases h0 with rfl | rfl
  · obtain ⟨Z, hZ⟩ : ∃ Z, img (.A :: t1 :: r) n =
        .B :: (if fl t1 = 0 then .A else .B) :: Z := ⟨_, rfl⟩
    rw [hZ]
    cases t1 with
    | A => rfl
    | B => rfl
    | C => rfl
    | O x => simp only [Good] at hg1; subst hg1; rfl
  · cases t1 with
    | A =>
      obtain ⟨Z, hZ⟩ : ∃ Z, img (.B :: .A :: r) n = .A :: .B :: Z := by
        rcases r with _ | ⟨t2, r⟩ <;> exact ⟨_, rfl⟩
      rw [hZ]; rfl
    | B =>
      obtain ⟨Z, hZ⟩ : ∃ Z, img (.B :: .B :: r) n = .B :: .A :: Z := by
        rcases r with _ | ⟨t2, r⟩ <;> exact ⟨_, rfl⟩
      rw [hZ]; rfl
    | C =>
      rcases r with _ | ⟨t2, r⟩ <;> rfl
    | O x =>
      obtain ⟨j, r', hr⟩ := drun_split r x (fun s hs => hv.good s (List.mem_cons_of_mem _ hs))
        hnr.tail (by simpa [List.getLast?_cons_cons] using hv.last)
      have hx : x = 1 := hg1
      subst hx
      have hctx : ctx (.B :: .O 1 :: r) = ([.B, .O 1], j + 1) := by
        show ((([Tok.B, Tok.O 1] : List Tok), dRun (Tok.O 1 :: r)) : List Tok × ℕ) = _
        rw [hr, dRun_replicate]
      rw [hctx]
      -- l'image : B, puis Θ depuis la phase M sur D^(j+1) C r'
      have himg : img (.B :: .O 1 :: r) n =
          .B :: (thetaL 0 (List.replicate j (.O 1) ++ .C :: r') (fl n)).1 ++
            (if n = .B then [.C] else []) := by
        rcases j with _ | j
        · have : r = .C :: r' := by simpa using hr
          subst this; rfl
        · have : r = .O 1 :: (List.replicate j (.O 1) ++ .C :: r') := by
            simpa [List.replicate_succ] using hr
          subst this; rfl
      rw [himg]
      rcases j with _ | j
      · obtain ⟨Z, hZ⟩ : ∃ Z, (thetaL 0 (List.replicate 0 (.O 1) ++ .C :: r') (fl n)).1 =
            .B :: Z := by
          rcases r' with _ | ⟨t2, r'⟩
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        rw [hZ]; rfl
      · rw [thetaL_D0]
        rcases j with _ | j
        · rfl
        · show ctx (.B :: .O 1 :: (List.replicate j (.O 1) ++ .C :: _ ++ _)) = _
          simp only [ctx, List.append_assoc, List.cons_append]
          rw [show (Tok.O 1 :: (List.replicate j (Tok.O 1) ++ Tok.C :: _)) =
            List.replicate (j + 1) (Tok.O 1) ++ Tok.C :: _ from rfl, dRun_replicate]
          rfl

/-! ## États (unité, contexte) et leurs enfants -/

abbrev State := List Tok × (List Tok × ℕ)

/-- Une suite d'unités munie de ses contextes : chacune reçoit le contexte de la suivante, la
dernière reçoit R. -/
def attach : List (List Tok) → (List Tok × ℕ) → List State
  | [], _ => []
  | [c], R => [(c, R)]
  | c :: c' :: cs, R => (c, ctx c') :: attach (c' :: cs) R

/-- **Enfants d'un état** (fonction `children` des scripts). -/
def children (s : State) : List State :=
  attach (kids s.1 (s.2.1.headD .A)) (nextCtx s.2)

theorem ctx_headD (v : List Tok) : (ctx v).1.headD .A = v.head?.getD .A := by
  rcases v with _ | ⟨t, _ | ⟨t', r⟩⟩
  · rfl
  · cases t <;> rfl
  · cases t <;> cases t' <;> rfl

theorem attach_append (R : List Tok × ℕ) (y : List Tok) (Y : List (List Tok)) :
    ∀ X : List (List Tok), X ≠ [] →
    attach (X ++ y :: Y) R = attach X (ctx y) ++ attach (y :: Y) R
  | [], h => absurd rfl h
  | [x], _ => rfl
  | x :: x' :: X, _ => by
    show (x, ctx x') :: attach (x' :: X ++ y :: Y) R = (x, ctx x') :: _
    rw [attach_append R y Y (x' :: X) (by simp)]; rfl

theorem ctx_first_kid (u : List Tok) (hu : IsUnit u)
    (hnr : u.IsChain (fun a b => noRise a b = true)) (n : Tok) (hn : n = .A ∨ n = .B) :
    ∃ p ps, kids u n = p :: ps ∧ ctx p = nextCtx (ctx u) := by
  have hne := headAB_ne_nil _ (img_headAB u hu n)
  obtain ⟨t, w, hw⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨q, qs, hq⟩ := units_cons_shape t w
  have hk : kids u n = (t :: q) :: qs := by simp only [kids, hw, hq]
  refine ⟨t :: q, qs, hk, ?_⟩
  have hp : IsUnit (t :: q) := kids_isUnit u hu n hn _ (by rw [hk]; simp)
  have hfl := kids_flatten u n
  rw [hk, List.flatten_cons] at hfl
  rw [← ctx_img u hu hnr n, ← hfl, ctx_append _ _ hp.len]
  -- le dernier bloc (C) est dans la queue
  have hl := hp.last
  rcases q with _ | ⟨t2, q⟩
  · exact absurd hp.len (by simp)
  · refine ⟨.C, ?_, rfl⟩
    rw [List.getLast?_cons_cons] at hl
    exact List.mem_of_getLast? hl

theorem kidsL_cons (v : List Tok) (u : List Tok) (r : List (List Tok)) :
    ∃ rest, kidsL (u :: r) v = kids u ((r.headD v).head?.getD .A) ++ rest := by
  rcases r with _ | ⟨u', r⟩
  · exact ⟨[], by simp [kidsL]⟩
  · exact ⟨_, rfl⟩

/-- **Les enfants des états d'une suite d'unités sont les états de la suite de leurs enfants**
(contextes compris). -/
theorem states_step (v : List Tok) (hv : IsUnit v) :
    ∀ (us : List (List Tok)) (u : List Tok),
    (∀ w ∈ u :: us, IsUnit w ∧ w.IsChain (fun a b => noRise a b = true)) →
    (attach (u :: us) (ctx v)).flatMap children = attach (kidsL (u :: us) v) (nextCtx (ctx v))
  | [], u, _ => by
    simp only [attach, List.flatMap_cons, List.flatMap_nil, List.append_nil, children, kidsL,
      ctx_headD]
  | u' :: r, u, h => by
    obtain ⟨hu', hnr'⟩ := h u' (by simp)
    have ih := states_step v hv r u' (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hn' := unit_headD (r.headD v) (by
      rcases r with _ | ⟨u'', r⟩
      · exact hv
      · exact (h u'' (by simp)).1)
    obtain ⟨rest, hrest⟩ := kidsL_cons v u' r
    obtain ⟨p, ps, hk, hctx⟩ := ctx_first_kid u' hu' hnr' _ hn'
    have hne : kids u (u'.head?.getD .A) ≠ [] := by
      have hu := (h u (by simp)).1
      obtain ⟨t, w, hw⟩ := List.exists_cons_of_ne_nil
        (headAB_ne_nil _ (img_headAB u hu (u'.head?.getD .A)))
      obtain ⟨q, qs, hq⟩ := units_cons_shape t w
      simp only [kids, hw, hq]; simp
    have e1 : attach (u :: u' :: r) (ctx v) = (u, ctx u') :: attach (u' :: r) (ctx v) := by
      rcases r with _ | ⟨u'', r⟩ <;> rfl
    have e2 : kidsL (u :: u' :: r) v = kids u (u'.head?.getD .A) ++ kidsL (u' :: r) v := rfl
    rw [e1, List.flatMap_cons, ih, e2, hrest, hk, List.cons_append,
      attach_append _ p (ps ++ rest) _ hne, hctx]
    simp only [children, ctx_headD]

/-! ## Coordonnées : composition de Θ, segments de chaîne -/

/-- **Composition de Θ** : lire xs puis ys. -/
theorem thetaL_append (y : Tok) (ys : List Tok) (f : ℕ) : ∀ (xs : List Tok) (k : ℕ), xs ≠ [] →
    thetaL k (xs ++ y :: ys) f =
      ((thetaL k xs (fl y)).1 ++ (thetaL (thetaL k xs (fl y)).2 (y :: ys) f).1,
        (thetaL (thetaL k xs (fl y)).2 (y :: ys) f).2)
  | [], _, h => absurd rfl h
  | [x], k, _ => rfl
  | x :: x' :: xs, k, _ => by
    have ih := thetaL_append y ys f (x' :: xs) (th x k (fl x')).2 (by simp)
    show ((th x k (fl x')).1 ++ (thetaL (th x k (fl x')).2 (x' :: xs ++ y :: ys) f).1,
      (thetaL (th x k (fl x')).2 (x' :: xs ++ y :: ys) f).2) = _
    rw [ih]
    simp only [thetaL, List.append_assoc]

/-- Une plage D^(j+1) en fin de liste, lue en phase B. -/
theorem thetaL_Dend (f : ℕ) : ∀ j, thetaL 0 (List.replicate (j + 1) (.O 1)) f =
    (List.replicate j (.O 1) ++ [if f = 0 then .C else .O 1], if f = 0 then 1 else 0)
  | 0 => rfl
  | j + 1 => by
    have ih := thetaL_Dend f j
    show thetaL 0 (.O 1 :: .O 1 :: List.replicate j (.O 1)) f = _
    have e : (Tok.O 1 :: List.replicate j (Tok.O 1)) = List.replicate (j + 1) (Tok.O 1) := rfl
    have h0 : th (Tok.O 1) 0 (fl (Tok.O 1)) = ([.O 1], 0) := rfl
    simp only [thetaL, h0]
    rw [e, ih]
    simp [List.replicate_succ]

/-- **Un segment de chaîne en phase M** : C D^r suivi d'un C donne D^(r+1) C, phase M. -/
theorem thetaL_seg (r : ℕ) : thetaL 1 (.C :: List.replicate r (.O 1)) 0 =
    (List.replicate (r + 1) (.O 1) ++ [.C], 1) := by
  rcases r with _ | j
  · rfl
  · show thetaL 1 (.C :: .O 1 :: List.replicate j (.O 1)) 0 = _
    have e : (Tok.O 1 :: List.replicate j (Tok.O 1)) = List.replicate (j + 1) (Tok.O 1) := rfl
    have h0 : th Tok.C 1 (fl (Tok.O 1)) = ([.O 1, .O 1], 0) := rfl
    simp only [thetaL, h0]
    rw [e, thetaL_Dend]
    simp [List.replicate_succ]

/-- Chaîne : (C D^r) pour chaque r de rs (de gauche à droite). -/
def chainT : List ℕ → List Tok
  | [] => []
  | r :: rs => .C :: (List.replicate r (.O 1) ++ chainT rs)

/-- Image d'une chaîne en phase M. -/
def chainImgT (rs : List ℕ) : List Tok := rs.flatMap (fun r => List.replicate (r + 1) (.O 1) ++ [.C])

/-- **Chaîne en phase M**, terminée par un C (dernière plage vide), suivie de la lettre f. -/
theorem thetaL_chainM (f : ℕ) : ∀ rs : List ℕ, thetaL 1 (chainT (rs ++ [0])) f =
    (chainImgT rs ++ [.O 1, if f = 0 then .C else .O 1], if f = 0 then 1 else 0)
  | [] => rfl
  | r :: rs => by
    have ih := thetaL_chainM f rs
    have e : chainT (r :: rs ++ [0]) =
        (.C :: List.replicate r (.O 1)) ++ (chainT (rs ++ [0])) := by
      simp [chainT]
    obtain ⟨z, zs, hz⟩ : ∃ z zs, chainT (rs ++ [0]) = .C :: zs ∧ z = Tok.C := by
      rcases rs with _ | ⟨r', rs⟩ <;> exact ⟨_, _, rfl, rfl⟩
    rw [e, hz.1, thetaL_append _ _ _ _ _ (by simp), ← hz.1]
    simp only [fl]
    rw [thetaL_seg, ih]
    simp [chainImgT, List.append_assoc]

/-! ## Image de la partie « tête + chaîne » d'une unité -/

def endT (f : ℕ) : List Tok := [.O 1, if f = 0 then .C else .O 1]

/-- Recharge : la chaîne lue depuis la phase B. -/
def rechargeOut : List ℕ → ℕ → List Tok
  | [], f => [.B, if f = 0 then .C else .O 1]
  | r :: rs, f => .B :: (List.replicate r (.O 1) ++ .C :: (chainImgT rs ++ endT f))

/-- Image de D^p puis de la chaîne (plages rs, puis une dernière plage vide), lue en phase k. -/
def tailOut (k p : ℕ) (rs : List ℕ) (f : ℕ) : List Tok :=
  if 2 ≤ p + (1 - k) then List.replicate (p - 1 - k) (.O 1) ++ .C :: (chainImgT rs ++ endT f)
  else if k = 1 ∧ p = 0 then chainImgT rs ++ endT f
  else rechargeOut rs f

theorem chainT_cons (rs : List ℕ) : ∃ z, chainT (rs ++ [0]) = .C :: z := by
  rcases rs with _ | ⟨r, rs⟩ <;> exact ⟨_, rfl⟩

theorem thetaL_C_D0 (r : ℕ) : thetaL 0 (.C :: List.replicate r (.O 1)) 0 =
    (.B :: (List.replicate r (.O 1) ++ [.C]), 1) := by
  rcases r with _ | j
  · rfl
  · show thetaL 0 (.C :: .O 1 :: List.replicate j (.O 1)) 0 = _
    have e : (Tok.O 1 :: List.replicate j (Tok.O 1)) = List.replicate (j + 1) (Tok.O 1) := rfl
    have h0 : th Tok.C 0 (fl (Tok.O 1)) = ([.B, .O 1], 0) := rfl
    simp only [thetaL, h0]
    rw [e, thetaL_Dend]
    simp [List.replicate_succ]

theorem thetaL_recharge (f : ℕ) (rs : List ℕ) :
    (thetaL 0 (chainT (rs ++ [0])) f).1 = rechargeOut rs f := by
  rcases rs with _ | ⟨r, rs⟩
  · rfl
  · obtain ⟨z, hz⟩ := chainT_cons rs
    have e : chainT (r :: rs ++ [0]) = (.C :: List.replicate r (.O 1)) ++ chainT (rs ++ [0]) := by
      simp [chainT]
    rw [e, hz, thetaL_append _ _ _ _ _ (by simp), ← hz]
    simp only [fl]
    rw [thetaL_C_D0, thetaL_chainM]
    simp [rechargeOut, endT, List.append_assoc]

/-- **Image de la tête D^p et de la chaîne**, lues en phase k. -/
theorem tail_theta (rs : List ℕ) (f : ℕ) (k : ℕ) (hk : k ≤ 1) (p : ℕ) :
    (thetaL k (List.replicate p (.O 1) ++ chainT (rs ++ [0])) f).1 = tailOut k p rs f := by
  obtain ⟨z, hz⟩ := chainT_cons rs
  have hM : (thetaL 1 (chainT (rs ++ [0])) f).1 = chainImgT rs ++ endT f := by
    rw [thetaL_chainM]; rfl
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases p with _ | _ | j
  · rcases hk' with rfl | rfl
    · simp only [List.replicate_zero, List.nil_append, tailOut]
      rw [thetaL_recharge]; simp
    · simp only [List.replicate_zero, List.nil_append, tailOut]
      rw [hM]; simp
  · rcases hk' with rfl | rfl
    · -- D C … en phase B
      have := thetaL_D0 z f 0
      rw [← hz] at this
      rw [show List.replicate (0 + 1) (Tok.O 1) = List.replicate 1 (Tok.O 1) from rfl] at this
      rw [this, hM]
      simp [tailOut]
    · -- D C … en phase M : recharge
      rw [hz]
      show (thetaL 1 (.O 1 :: .C :: z) f).1 = _
      have h0 : th (Tok.O 1) 1 (fl Tok.C) = ([], 0) := rfl
      simp only [thetaL, h0, List.nil_append]
      rw [← hz, thetaL_recharge]
      simp [tailOut]
  · rcases hk' with rfl | rfl
    · have := thetaL_D0 z f (j + 1)
      rw [← hz] at this
      rw [this, hM]
      simp [tailOut]
    · rw [hz]
      show (thetaL 1 (.O 1 :: (List.replicate (j + 1) (.O 1) ++ .C :: z)) f).1 = _
      have e : List.replicate (j + 1) (Tok.O 1) ++ Tok.C :: z =
          .O 1 :: (List.replicate j (.O 1) ++ .C :: z) := rfl
      have h0 : th (Tok.O 1) 1 (fl (Tok.O 1)) = ([], 0) := rfl
      rw [e]
      simp only [thetaL, h0, List.nil_append]
      rw [← e, thetaL_D0, ← hz, hM]
      simp [tailOut]

/-! ## Image d'une unité en coordonnées -/

/-- Unité en coordonnées : mot actif a, tête D^p, chaîne C D^(r) … puis un C final. -/
def mkU (a : List Tok) (p : ℕ) (rs : List ℕ) : List Tok :=
  a ++ List.replicate p (.O 1) ++ chainT (rs ++ [0])

/-- Lecture du mot actif (depuis l'entrée de l'unité), g = première lettre de ce qui suit. -/
def aOut (a : List Tok) (g : ℕ) : List Tok × ℕ :=
  match a with
  | [.B] => ([if g = 0 then .A else .B], 1)
  | .B :: t :: r => ((if fl t = 0 then .A else .B) :: (thetaL 1 (t :: r) g).1,
      (thetaL 1 (t :: r) g).2)
  | _ => thetaL 1 a g

theorem tail_cons (p : ℕ) (rs : List ℕ) :
    ∃ ys, List.replicate p (.O 1) ++ chainT (rs ++ [0]) =
      (if p = 0 then Tok.C else Tok.O 1) :: ys := by
  obtain ⟨z, hz⟩ := chainT_cons rs
  rcases p with _ | p
  · exact ⟨z, by simp [hz]⟩
  · exact ⟨_, rfl⟩

theorem thetaL_snd_le (f : ℕ) : ∀ (ts : List Tok) (k : ℕ), k ≤ 1 → (thetaL k ts f).2 ≤ 1
  | [], k, hk => hk
  | [t], k, _ => th_snd_le t k f
  | t :: t' :: ts, k, _ => thetaL_snd_le f (t' :: ts) _ (th_snd_le t k (fl t'))

theorem aOut_snd_le (a : List Tok) (g : ℕ) : (aOut a g).2 ≤ 1 := by
  unfold aOut
  split
  · exact le_refl 1
  · exact thetaL_snd_le g _ 1 le_rfl
  · exact thetaL_snd_le g _ 1 le_rfl

/-- **Image d'une unité en coordonnées.** -/
theorem imgT_mkU (a : List Tok) (ha : a.head? = some .A ∨ a.head? = some .B)
    (p : ℕ) (rs : List ℕ) (f : ℕ) :
    (imgT (mkU a p rs) f).1 =
      (aOut a (if p = 0 then 0 else 1)).1 ++
        tailOut (aOut a (if p = 0 then 0 else 1)).2 p rs f := by
  obtain ⟨ys, hys⟩ := tail_cons p rs
  have hg : fl (if p = 0 then Tok.C else Tok.O 1) = if p = 0 then 0 else 1 := by
    split <;> rfl
  have hT : ∀ k, k ≤ 1 → (thetaL k ((if p = 0 then Tok.C else Tok.O 1) :: ys) f).1 =
      tailOut k p rs f := by
    intro k hk; rw [← hys]; exact tail_theta rs f k hk p
  have hm : mkU a p rs = a ++ (if p = 0 then Tok.C else Tok.O 1) :: ys := by
    rw [mkU, List.append_assoc, hys]
  rw [hm]
  rcases a with _ | ⟨t, a'⟩
  · simp at ha
  · simp only [List.head?_cons, Option.some.injEq] at ha
    rcases ha with rfl | rfl
    · -- le mot actif commence par A : lecture directe en phase M
      have e1 : imgT (Tok.A :: a' ++ (if p = 0 then Tok.C else Tok.O 1) :: ys) f =
          thetaL 1 (Tok.A :: a' ++ (if p = 0 then Tok.C else Tok.O 1) :: ys) f := rfl
      have e2 : aOut (Tok.A :: a') (if p = 0 then 0 else 1) =
          thetaL 1 (Tok.A :: a') (if p = 0 then 0 else 1) := rfl
      rw [e1, e2, thetaL_append _ _ _ _ _ (by simp), hg,
        hT _ (thetaL_snd_le _ _ _ le_rfl)]
    · rcases a' with _ | ⟨t2, r⟩
      · have e1 : imgT (Tok.B :: (if p = 0 then Tok.C else Tok.O 1) :: ys) f =
            ((if fl (if p = 0 then Tok.C else Tok.O 1) = 0 then .A else .B) ::
              (thetaL 1 ((if p = 0 then Tok.C else Tok.O 1) :: ys) f).1,
              (thetaL 1 ((if p = 0 then Tok.C else Tok.O 1) :: ys) f).2) := rfl
        have e2 : aOut [Tok.B] (if p = 0 then 0 else 1) =
            ([if (if p = 0 then 0 else 1) = 0 then .A else .B], 1) := rfl
        rw [List.singleton_append, e1, e2, hg, hT 1 le_rfl]
        rfl
      · have e1 : imgT (Tok.B :: t2 :: (r ++ (if p = 0 then Tok.C else Tok.O 1) :: ys)) f =
            ((if fl t2 = 0 then .A else .B) ::
              (thetaL 1 (t2 :: r ++ (if p = 0 then Tok.C else Tok.O 1) :: ys) f).1,
              (thetaL 1 (t2 :: r ++ (if p = 0 then Tok.C else Tok.O 1) :: ys) f).2) := rfl
        have e2 : aOut (Tok.B :: t2 :: r) (if p = 0 then 0 else 1) =
            ((if fl t2 = 0 then .A else .B) :: (thetaL 1 (t2 :: r) (if p = 0 then 0 else 1)).1,
              (thetaL 1 (t2 :: r) (if p = 0 then 0 else 1)).2) := rfl
        rw [List.cons_append, List.cons_append, e1, e2,
          thetaL_append _ _ _ _ _ (by simp), hg, hT _ (thetaL_snd_le _ _ _ le_rfl)]
        rfl

/-! ## Forme unifiée de l'image : X ++ pre ++ D^m ++ chaîne -/

/-- C final ajouté quand l'unité suivante commence par B (f = 1). -/
def eT (f : ℕ) : List Tok := if f = 0 then [] else [.C]

/-- Queue d'unité : D^m puis la chaîne rs, puis un C final. -/
def mkTail (m : ℕ) (rs : List ℕ) : List Tok := List.replicate m (.O 1) ++ chainT (rs ++ [0])

/-- (préfixe, tête, plages) de la partie « tête + chaîne » de l'image. -/
def ytri (k p : ℕ) (rs : List ℕ) (f : ℕ) : List Tok × ℕ × List ℕ :=
  if 2 ≤ p + (1 - k) then ([], p - 1 - k, rs.map (· + 1) ++ [1 + f])
  else if k = 1 ∧ p = 0 then
    (match rs with
      | [] => ([], 1 + f, [])
      | r :: rs' => ([], r + 1, rs'.map (· + 1) ++ [1 + f]))
  else
    (match rs with
      | [] => ([.B], f, [])
      | r :: rs' => ([.B], r, rs'.map (· + 1) ++ [1 + f]))

theorem chainImgT_cons (r : ℕ) (rs : List ℕ) :
    chainImgT (r :: rs) = List.replicate (r + 1) (.O 1) ++ .C :: chainImgT rs := by
  simp [chainImgT]

theorem chain_shift (f : ℕ) (hf : f ≤ 1) : ∀ rs : List ℕ,
    Tok.C :: (chainImgT rs ++ (endT f ++ eT f)) = chainT (rs.map (· + 1) ++ [1 + f, 0])
  | [] => by
    have hf' : f = 0 ∨ f = 1 := by omega
    rcases hf' with rfl | rfl <;> rfl
  | r :: rs => by
    have ih := chain_shift f hf rs
    rw [chainImgT_cons, List.append_assoc, List.cons_append, ih]
    rfl

theorem tail_formula (k p : ℕ) (hk : k ≤ 1) (rs : List ℕ) (f : ℕ) (hf : f ≤ 1) :
    tailOut k p rs f ++ eT f =
      (ytri k p rs f).1 ++ mkTail (ytri k p rs f).2.1 (ytri k p rs f).2.2 := by
  have hs := chain_shift f hf
  unfold tailOut ytri
  split
  · simp only [mkTail, List.append_assoc, List.cons_append, List.nil_append]
    rw [hs]
  · split
    · rcases rs with _ | ⟨r, rs⟩
      · have hf' : f = 0 ∨ f = 1 := by omega
        rcases hf' with rfl | rfl <;> rfl
      · simp only [mkTail, List.nil_append, List.append_assoc]
        rw [chainImgT_cons, List.append_assoc, List.cons_append, hs]
        try simp
    · rcases rs with _ | ⟨r, rs⟩
      · have hf' : f = 0 ∨ f = 1 := by omega
        rcases hf' with rfl | rfl <;> rfl
      · simp only [rechargeOut, mkTail, List.cons_append, List.append_assoc]
        rw [hs]; try simp

/-! ## Découpage de l'image : pièces concrètes et héritier -/

theorem units_mem_ne_nil : ∀ (w : List Tok), ∀ p ∈ units w, p ≠ []
  | [] => by simp [units]
  | t :: w => by
    intro p hp
    have ih := units_mem_ne_nil w
    rw [units_cons] at hp
    rcases h : units w with _ | ⟨q, qs⟩
    · rw [h] at hp; simp [consU] at hp; subst hp; simp
    · rw [h] at hp ih
      simp only [consU] at hp
      split at hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · exact ih p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · exact ih p (List.mem_cons_of_mem _ hp)

theorem units_noAB (T : List Tok) (hT : ∀ t ∈ T, isAB t = false) : T ≠ [] → units T = [T] := by
  induction T with
  | nil => intro h; exact absurd rfl h
  | cons t T ih =>
    intro _
    rcases T with _ | ⟨t', T'⟩
    · rfl
    · rw [units_cons, ih (fun s hs => hT s (List.mem_cons_of_mem _ hs)) (by simp)]
      simp [consU, headAB, hT t' (by simp)]

/-- **Prolonger un mot par une queue sans A/B** : seule la dernière pièce change. -/
theorem units_append_noAB (T : List Tok) (hT : ∀ t ∈ T, isAB t = false) :
    ∀ X : List Tok, X ≠ [] → ∃ init last, units X = init ++ [last] ∧
      units (X ++ T) = init ++ [last ++ T]
  | [], h => absurd rfl h
  | [x], _ => by
    refine ⟨[], [x], rfl, ?_⟩
    rcases T with _ | ⟨t, T'⟩
    · rfl
    · rw [List.singleton_append, units_cons, units_noAB _ hT (by simp)]
      simp [consU, headAB, hT t (by simp)]
  | x :: x' :: X, _ => by
    obtain ⟨init, last, h1, h2⟩ := units_append_noAB T hT (x' :: X) (by simp)
    have hlast : last ≠ [] := units_mem_ne_nil (x' :: X) last (by rw [h1]; simp)
    rw [units_cons, h1, List.cons_append, units_cons, h2]
    rcases init with _ | ⟨q, qs⟩
    · simp only [List.nil_append, consU]
      have hh : headAB (last ++ T) = headAB last := headAB_append _ _ hlast
      rw [hh]
      split
      · exact ⟨[[x]], last, rfl, rfl⟩
      · exact ⟨[], x :: last, rfl, rfl⟩
    · refine ⟨consU x (q :: qs), last, ?_, ?_⟩
      · rw [List.cons_append, consU_append]
      · rw [List.cons_append, consU_append]

theorem chainT_noAB : ∀ rs : List ℕ, ∀ t ∈ chainT rs, isAB t = false
  | [] => by simp [chainT]
  | r :: rs => by
    intro t ht
    simp only [chainT, List.mem_cons, List.mem_append, List.mem_replicate] at ht
    rcases ht with rfl | ⟨_, rfl⟩ | ht
    · rfl
    · rfl
    · exact chainT_noAB rs t ht

theorem mkTail_noAB (m : ℕ) (rs : List ℕ) : ∀ t ∈ mkTail m rs, isAB t = false := by
  intro t ht
  simp only [mkTail, List.mem_append, List.mem_replicate] at ht
  rcases ht with ⟨_, rfl⟩ | ht
  · rfl
  · exact chainT_noAB _ t ht

theorem aOut_ne_nil (a : List Tok) (ha : a.head? = some .A ∨ a.head? = some .B) (g : ℕ)
    (hgle : g ≤ 1) (hg : ∀ t ∈ a, Good t) : (aOut a g).1 ≠ [] := by
  rcases a with _ | ⟨t, a'⟩
  · simp at ha
  · simp only [List.head?_cons, Option.some.injEq] at ha
    rcases ha with rfl | rfl
    · obtain ⟨g', _, rest, h⟩ := thetaL_cons Tok.A a' 1 g hgle
        (fun s hs => hg s (List.mem_cons_of_mem _ hs))
      show (thetaL 1 (Tok.A :: a') g).1 ≠ []
      rw [h]; simp [th]
    · rcases a' with _ | ⟨t2, r⟩ <;> simp [aOut]

/-- **Enfants d'une unité en coordonnées** : les pièces de X ++ pre (concrètes), dont la
dernière est prolongée par D^m ++ chaîne (l'héritier). -/
theorem kids_mkU (a : List Tok) (ha : a.head? = some .A ∨ a.head? = some .B)
    (hg : ∀ t ∈ a, Good t) (p : ℕ) (rs : List ℕ) (n : Tok) (hn : n = .A ∨ n = .B) :
    ∃ init last,
      units ((aOut a (if p = 0 then 0 else 1)).1 ++
        (ytri (aOut a (if p = 0 then 0 else 1)).2 p rs (fl n)).1) = init ++ [last] ∧
      kids (mkU a p rs) n = init ++ [last ++ mkTail
        (ytri (aOut a (if p = 0 then 0 else 1)).2 p rs (fl n)).2.1
        (ytri (aOut a (if p = 0 then 0 else 1)).2 p rs (fl n)).2.2] := by
  have hfn : fl n ≤ 1 := by rcases hn with rfl | rfl <;> simp [fl]
  have he : (if n = .B then [Tok.C] else []) = eT (fl n) := by
    rcases hn with rfl | rfl <;> rfl
  have hne : (aOut a (if p = 0 then 0 else 1)).1 ≠ [] :=
    aOut_ne_nil a ha _ (by split <;> simp) hg
  obtain ⟨init, last, h1, h2⟩ := units_append_noAB _ (mkTail_noAB
    (ytri (aOut a (if p = 0 then 0 else 1)).2 p rs (fl n)).2.1
    (ytri (aOut a (if p = 0 then 0 else 1)).2 p rs (fl n)).2.2)
    ((aOut a (if p = 0 then 0 else 1)).1 ++
      (ytri (aOut a (if p = 0 then 0 else 1)).2 p rs (fl n)).1) (by simp [hne])
  refine ⟨init, last, h1, ?_⟩
  rw [← h2, kids, img, imgT_mkU a ha, he, List.append_assoc,
    tail_formula _ _ (aOut_snd_le _ _) _ _ hfn, List.append_assoc]

/-! ## Vues (abstraction finie des états) et leurs enfants symboliques -/

/-- Seuil des compteurs : une valeur > PP est « big », codée PP + 1. -/
def PP : ℕ := 6

def cl (x : ℕ) : ℕ := min x (PP + 1)

/-- Vue d'un état : mot actif, tête plafonnée, chaîne (exacte si courte ; si longue, seule la
classe de la plage gauche quand la tête est vide), contexte plafonné. -/
structure View where
  a : List Tok
  p : ℕ
  lg : Bool
  rs : List ℕ
  R : List Tok × ℕ
  deriving DecidableEq, Repr

def chainV (p : ℕ) (rs : List ℕ) : Bool × List ℕ :=
  if rs.length + 1 ≤ PP + 1 then (false, rs) else (true, if p = 0 then [cl (rs.headD 0)] else [])

def viewOf (a : List Tok) (p : ℕ) (rs : List ℕ) (R : List Tok × ℕ) : View :=
  ⟨a, cl p, (chainV p rs).1, (chainV p rs).2, (R.1, cl R.2)⟩

/-- Lecture des plages : tête, plages de la chaîne, dernière plage. -/
def runsAux : List Tok → ℕ → List ℕ → List ℕ
  | [], cur, acc => (cur :: acc).reverse
  | .C :: r, cur, acc => runsAux r 0 (cur :: acc)
  | _ :: r, cur, acc => runsAux r (cur + 1) acc

/-- Vue d'un état concret. -/
def alpha (s : State) : View :=
  viewOf (s.1.takeWhile isAB) ((runsAux (s.1.dropWhile isAB) 0 []).headD 0)
    ((runsAux (s.1.dropWhile isAB) 0 []).tail.dropLast) s.2

/-- Successeur sur les classes (big reste big). -/
def clS (x : ℕ) : ℕ := cl (x + 1)

/-- **Enfants symboliques d'une vue** : liste des issues possibles (choix de la tête et de q
quand ils sont « big »). Miroir de `scripts/views2f.py`. -/
def vkidsF (A : View) : List (List View) :=
  let two := A.R.1
  let f := fl (two.headD .A)
  let ps := if A.p = PP + 1 then [PP + 1, PP + 2, PP + 3] else [A.p]
  let qs := if two = [.B, .O 1] ∧ A.R.2 = PP + 1 then [PP + 1, PP + 2, PP + 3] else [A.R.2]
  ps.flatMap fun p =>
    let g := if p = 0 then 0 else 1
    let X := (aOut A.a g).1
    let k := (aOut A.a g).2
    -- (préfixe, classe de m, chaîne rs2 : exacte, ou longue avec classe de plage gauche)
    let y : List Tok × ℕ × (Bool × List ℕ) :=
      if 2 ≤ p + (1 - k) then
        ([], cl (p - 1 - k), if A.lg then (true, [PP + 1]) else (false, A.rs.map (· + 1) ++ [1 + f]))
      else
        let plus := decide (k = 1 ∧ p = 0)
        let pre := if plus then [] else [Tok.B]
        if A.lg then
          let lc := if p = 0 then A.rs.headD (PP + 1) else PP + 1
          (pre, cl (if plus then lc + 1 else lc), (true, [PP + 1]))
        else
          match A.rs with
          | [] => (pre, if plus then 1 + f else f, (false, []))
          | r :: rs' => (pre, if plus then r + 1 else r, (false, rs'.map (· + 1) ++ [1 + f]))
    let W := units (X ++ y.1)
    let init := W.dropLast
    let last := W.getLast?.getD []
    let aW := last.takeWhile isAB
    let c := last.length - aW.length
    let m := y.2.1
    let pH := if c = 0 then m else 0
    let rsH : Bool × List ℕ :=
      if c = 0 then y.2.2
      else if y.2.2.1 then (true, [if 2 ≤ c then 0 else cl m])
      else (false, List.replicate (c - 1) 0 ++ m :: y.2.2.2)
    let chH : Bool × List ℕ := if rsH.1 then (true, if pH = 0 then rsH.2 else []) else chainV pH rsH.2
    let ctxH : List Tok × ℕ :=
      if 2 ≤ aW.length then (aW.take 2, 0)
      else if aW = [.A] then ([.A, if 1 ≤ c ∨ pH = 0 then .C else .O 1], 0)
      else if 1 ≤ c ∨ pH = 0 then ([.B, .C], 0) else ([.B, .O 1], cl pH)
    let ctxs : List (List Tok × ℕ) := (init.drop 1).map (fun w => (w.take 2, 0)) ++ [ctxH]
    let initV := (init.zip ctxs).map fun (w, cx) =>
      (⟨w.takeWhile isAB, 0, false,
        List.replicate (w.length - (w.takeWhile isAB).length - 1) 0, cx⟩ : View)
    qs.map fun q =>
      let Rn := nextCtx (two, q)
      initV ++ [⟨aW, cl pH, chH.1, chH.2, (Rn.1, cl Rn.2)⟩]

end OMA.S_oeis_a289176


-- ===== Link.lean =====

/-!
# OEIS A289176 — raccord entre l'arbre des états et le point fixe x (R1)

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

À compiler après `FixedPoint.lean`, `TreeSeq.lean` et `Blocks.lean` (même espace de noms) :
`bash scripts/lean_bundle.sh <sortie> FixedPoint.lean TreeSeq.lean Blocks.lean Link.lean -- …`.
-/

namespace OMA.S_oeis_a289176

/-- **Relecture** : une suite de blocs admissibles, enchaînés par `okPair` et ne finissant pas
par un `O`, se relit à l'identique. -/
theorem toks_word_append : ∀ ts : List Tok, (∀ t ∈ ts, Good t) →
    ts.IsChain (fun a b => okPair a b = true) → (∀ t ∈ ts.getLast?, isO t = false) →
    ∀ m : List ℕ, toks (ts.flatMap word ++ m) = ts ++ toks m
  | [], _, _, _, m => by simp
  | [t], hg, _, hl, m => by
    have ht : isO t = false := hl t (by simp)
    rcases t with _ | _ | _ | x <;> simp_all [isO, word, toks]
  | t :: t' :: ts, hg, hc, hl, m => by
    have ih := toks_word_append (t' :: ts) (fun s hs => hg s (List.mem_cons_of_mem _ hs))
      hc.tail (by simpa [List.getLast?_cons_cons] using hl) m
    have hp : okPair t t' = true := hc.rel
    have hgt : Good t := hg t (by simp)
    have hgt' : Good t' := hg t' (by simp)
    rw [List.flatMap_cons, List.append_assoc]
    show _ = t :: (t' :: ts ++ toks m)
    rw [← ih]
    rcases t with _ | _ | _ | x
    · rfl
    · rfl
    · rfl
    · simp only [Good] at hgt; subst hgt
      rcases t' with _ | _ | _ | y
      · simp [okPair] at hp
      · simp [okPair] at hp
      · rfl
      · simp only [Good] at hgt'; subst hgt'; rfl

/-! ## L'arbre des états de x -/

/-- Le deuxième état de x : l'unité B D C, de contexte B B. -/
def s1 : State := ([.B, .O 1, .C], ([.B, .B], 0))

/-- Enfants dans l'arbre de x : la racine `none` (unité A C lue en phase B) a pour enfants
elle-même et `s1` ; un état ordinaire a ses `children`. -/
def chP : Option State → List (Option State)
  | none => [none, some s1]
  | some s => (children s).map some

/-- Unité portée par un sommet. -/
def unitOf : Option State → List Tok
  | none => [.A, .C]
  | some s => s.1

/-- Unité bien formée et sans remontée. -/
def UOK (u : List Tok) : Prop := IsUnit u ∧ u.IsChain (fun a b => noRise a b = true)

theorem kids_UOK (u : List Tok) (hu : IsUnit u) (n : Tok) (hn : n = .A ∨ n = .B) :
    ∀ p ∈ kids u n, UOK p := fun p hp =>
  ⟨kids_isUnit u hu n hn p hp, units_noRise _ p hp⟩

theorem kidsL_UOK (v : List Tok) (hv : IsUnit v) : ∀ us : List (List Tok),
    (∀ u ∈ us, IsUnit u) → ∀ p ∈ kidsL us v, UOK p
  | [], _ => by simp [kidsL]
  | [u], h => fun p hp => kids_UOK u (h u (by simp)) _ (unit_headD v hv) p hp
  | u :: u' :: r, h => by
    intro p hp
    simp only [kidsL, List.mem_append] at hp
    rcases hp with hp | hp
    · exact kids_UOK u (h u (by simp)) _ (unit_headD u' (h u' (by simp))) p hp
    · exact kidsL_UOK v hv (u' :: r) (fun w hw => h w (List.mem_cons_of_mem _ hw)) p hp

theorem flatMap_chP_some (L : List State) :
    (L.map some).flatMap chP = (L.flatMap children).map some := by
  induction L with
  | nil => rfl
  | cons s L ih => simp [chP, ih]

theorem UOK_BDC : UOK [.B, .O 1, .C] :=
  ⟨⟨by simp [Good], by simp, by simp, rfl⟩, by decide⟩

theorem UOK_BBDC : UOK [.B, .B, .O 1, .C] :=
  ⟨⟨by simp [Good], by simp, by simp, rfl⟩, by decide⟩

/-- **Forme des générations** : à partir de la génération 1, `gen k` est la racine suivie des
états d'une suite d'unités bien formées commençant par B D C, la dernière ayant pour
contexte celui d'une unité bien formée v. -/
theorem gen_form : ∀ k, ∃ Us v, UOK v ∧ (∀ u ∈ Us, UOK u) ∧
    TreeSeq.gen chP none (k + 1) = none :: (attach ([.B, .O 1, .C] :: Us) (ctx v)).map some
  | 0 => ⟨[], [.B, .B, .O 1, .C], UOK_BBDC, by simp, rfl⟩
  | k + 1 => by
    obtain ⟨Us, v, hv, hUs, hg⟩ := gen_form k
    have hall : ∀ w ∈ [.B, .O 1, .C] :: Us, IsUnit w ∧ w.IsChain (fun a b => noRise a b = true) := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact UOK_BDC
      · exact hUs w hw
    have hstep := states_step v hv.1 Us [.B, .O 1, .C] hall
    obtain ⟨p, ps, hk, hctx⟩ := ctx_first_kid v hv.1 hv.2 .A (Or.inl rfl)
    -- les enfants de la suite d'unités
    set K := kidsL ([.B, .O 1, .C] :: Us) v with hK
    have hKu : ∀ w ∈ K, UOK w :=
      kidsL_UOK v hv.1 _ (fun w hw => (hall w hw).1)
    obtain ⟨rest, hrest⟩ := kidsL_cons v [.B, .O 1, .C] Us
    have hn : (Us.headD v).head?.getD .A = .A ∨ (Us.headD v).head?.getD .A = .B := by
      rcases Us with _ | ⟨u, Us⟩
      · exact unit_headD v hv.1
      · exact unit_headD u (hUs u (by simp)).1
    obtain ⟨q, qs, hq, hqctx⟩ := ctx_first_kid [.B, .O 1, .C] UOK_BDC.1 UOK_BDC.2 _ hn
    have hKne : K = q :: (qs ++ rest) := by rw [hK, hrest, hq]; rfl
    have hctxq : ctx q = ([.B, .B], 0) := by rw [hqctx]; rfl
    refine ⟨K, p, kids_UOK v hv.1 .A (Or.inl rfl) p (by rw [hk]; simp), hKu, ?_⟩
    show (TreeSeq.gen chP none (k + 1)).flatMap chP = _
    rw [hg, List.flatMap_cons, flatMap_chP_some, hstep, ← hctx, hKne]
    simp only [chP, attach, hctxq, List.map_cons, s1]
    rfl

/-! ## Les états le long de la suite σ -/

theorem attach_length (R : List Tok × ℕ) : ∀ X : List (List Tok), (attach X R).length = X.length
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    show ((c, ctx c') :: attach (c' :: cs) R).length = _
    rw [List.length_cons, attach_length R (c' :: cs)]; rfl

theorem attach_getElem? (R : List Tok × ℕ) : ∀ (X : List (List Tok)) (j : ℕ) (hj : j + 1 < X.length),
    (attach X R)[j]? = some (X[j], ctx X[j + 1])
  | [], _, hj => by simp at hj
  | [_], _, hj => by simp at hj
  | c :: c' :: cs, 0, _ => rfl
  | c :: c' :: cs, j + 1, hj => by
    show ((c, ctx c') :: attach (c' :: cs) R)[j + 1]? = _
    rw [List.getElem?_cons_succ, attach_getElem? R (c' :: cs) j (by simp at hj ⊢; omega)]
    rfl

theorem attach_map_fst (R : List Tok × ℕ) : ∀ X : List (List Tok),
    (attach X R).map Prod.fst = X
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    show (c, ctx c').1 :: (attach (c' :: cs) R).map Prod.fst = _
    rw [attach_map_fst R (c' :: cs)]

theorem attach_mem (R : List Tok × ℕ) (P : List Tok → Prop) (Q : (List Tok × ℕ) → Prop)
    (hR : Q R) : ∀ X : List (List Tok), (∀ u ∈ X, P u ∧ Q (ctx u)) →
    ∀ s ∈ attach X R, P s.1 ∧ Q s.2
  | [], _ => by simp [attach]
  | [c], h => by
    intro s hs; simp [attach] at hs; subst hs; exact ⟨(h c (by simp)).1, hR⟩
  | c :: c' :: cs, h => by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨(h c (by simp)).1, (h c' (by simp)).2⟩
    · exact attach_mem R P Q hR (c' :: cs) (fun u hu => h u (List.mem_cons_of_mem _ hu)) s hs

/-- Un état « bon » : unité bien formée, contexte fourni par une unité bien formée. -/
def GoodS (s : State) : Prop := UOK s.1 ∧ ∃ w, UOK w ∧ s.2 = ctx w

theorem kids_ne_nil (u : List Tok) (hu : IsUnit u) (n : Tok) : kids u n ≠ [] := by
  obtain ⟨t, w, hw⟩ := List.exists_cons_of_ne_nil (headAB_ne_nil _ (img_headAB u hu n))
  obtain ⟨q, qs, hq⟩ := units_cons_shape t w
  simp only [kids, hw, hq]; simp

theorem attach_ne_nil (R : List Tok × ℕ) : ∀ X : List (List Tok), X ≠ [] → attach X R ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [attach]
  | _ :: _ :: _, _ => by simp [attach]

theorem children_ne_nil (s : State) (hs : GoodS s) : children s ≠ [] :=
  attach_ne_nil _ _ (kids_ne_nil s.1 hs.1.1 _)

theorem gen_good (k : ℕ) : ∀ x ∈ TreeSeq.gen chP none (k + 1), ∀ s, x = some s → GoodS s := by
  obtain ⟨Us, v, hv, hUs, hg⟩ := gen_form k
  rw [hg]
  intro x hx s hxs
  subst hxs
  rcases List.mem_cons.mp hx with h | h
  · cases h
  · obtain ⟨s', hs', he⟩ := List.mem_map.mp h
    cases he
    exact attach_mem (ctx v) UOK (fun R => ∃ w, UOK w ∧ R = ctx w) ⟨v, hv, rfl⟩ _
      (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨UOK_BDC, _, UOK_BDC, rfl⟩
        · exact ⟨hUs u hu, u, hUs u hu, rfl⟩) s hs'

theorem chP_ne_nil : ∀ k, ∀ x ∈ TreeSeq.gen chP none k, chP x ≠ []
  | 0, x, hx => by simp [TreeSeq.gen] at hx; subst hx; simp [chP]
  | k + 1, x, hx => by
    rcases x with _ | s
    · simp [chP]
    · simp only [chP, ne_eq, List.map_eq_nil_iff]
      exact children_ne_nil s (gen_good k _ hx s rfl)

theorem chP_root : ∃ t0 t, chP none = none :: t0 :: t := ⟨some s1, [], rfl⟩

/-- **Les états de x** : pour i ≥ 1, σ i est un bon état dont le contexte est celui de l'unité
de σ (i+1). -/
theorem sig_state (i : ℕ) (hi : 1 ≤ i) : ∃ s, TreeSeq.sig chP none i = some s ∧ UOK s.1 ∧
    s.2 = ctx (unitOf (TreeSeq.sig chP none (i + 1))) := by
  obtain ⟨Us, v, hv, hUs, hg⟩ := gen_form (i + 1)
  set X := [Tok.B, .O 1, .C] :: Us with hX
  have hlen := TreeSeq.gen_length chP_root chP_ne_nil (i + 2)
  rw [hg, List.length_cons, List.length_map, attach_length] at hlen
  have hj : (i - 1) + 1 < X.length := by omega
  have h1 := TreeSeq.gen_getElem? chP_root chP_ne_nil (i + 2) i (by
    rw [hg]; simp [attach_length]; omega)
  have h2 := TreeSeq.gen_getElem? chP_root chP_ne_nil (i + 2) (i + 1) (by
    rw [hg]; simp [attach_length]; omega)
  rw [hg] at h1 h2
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [List.getElem?_cons_succ, List.getElem?_map, attach_getElem? _ X i' (by omega)] at h1
  rw [List.getElem?_cons_succ, List.getElem?_map] at h2
  have hfst := congrArg (fun L => L[i' + 1]?) (attach_map_fst (ctx v) X)
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show i' + 1 < X.length by omega)] at hfst
  obtain ⟨p, hp, hp1⟩ := Option.map_eq_some_iff.mp hfst
  rw [hp] at h2
  simp only [Option.map_some, Option.some.injEq] at h1 h2
  refine ⟨_, h1.symm, ?_, ?_⟩
  · exact (show X[i'] ∈ X from List.getElem_mem _) |> fun hm => by
      rcases List.mem_cons.mp hm with h | h
      · rw [h]; exact UOK_BDC
      · exact hUs _ h
  · rw [← h2]; simp [unitOf, hp1]

/-! ## Le mot de l'arbre est un point fixe de `step` -/

theorem noRise_okPair (a b : Tok) (h : noRise a b = true) : okPair a b = true := by
  cases a <;> cases b <;> simp_all [noRise, okPair, isAB]

/-- Relecture d'une unité bien formée. -/
theorem toks_unit (u : List Tok) (hu : UOK u) (m : List ℕ) :
    toks (u.flatMap word ++ m) = u ++ toks m :=
  toks_word_append u hu.1.good (hu.2.imp (fun {a b} h => noRise_okPair a b h))
    (by intro t ht; rw [hu.1.last] at ht; cases ht; rfl) m

theorem toks_AC (m : List ℕ) : toks ([Tok.A, .C].flatMap word ++ m) = [.A, .C] ++ toks m := rfl

/-- **Une unité et sa suivante**, au niveau des lettres. -/
theorem unit_word (u v : List Tok) (hu : IsUnit u) (hv : IsUnit v) :
    (u.flatMap sigma).take (entry u) ++ (img u (v.head?.getD .A)).flatMap word =
      u.flatMap sigma ++ (v.flatMap sigma).take (entry v) := by
  have h := congrArg (fun L => L.flatMap word) (unit_step u v hu hv [])
  simp only [List.append_nil, flatMap_word, List.flatMap_append] at h
  rw [List.drop_append_of_le_length (entry_le u hu)] at h
  have e1 := List.take_append_drop (entry u) (u.flatMap sigma)
  have e2 := List.take_append_drop (entry v) (v.flatMap sigma)
  have key : (u.flatMap sigma).take (entry u) ++ (img u (v.head?.getD .A)).flatMap word ++
      (v.flatMap sigma).drop (entry v) =
      u.flatMap sigma ++ (v.flatMap sigma).take (entry v) ++ (v.flatMap sigma).drop (entry v) := by
    rw [List.append_assoc, ← h, ← List.append_assoc, e1, List.append_assoc, e2]
  exact List.append_cancel_right key

/-- La suite des sommets de l'arbre de x et le nombre d'enfants des M premiers. -/
def sx (i : ℕ) : Option State := TreeSeq.sig chP none i
def cx (M : ℕ) : ℕ := TreeSeq.cnt chP none M

/-- Mot des M premières unités, et son image par σ. -/
def Yw (M : ℕ) : List ℕ := (List.range M).flatMap (fun i => (unitOf (sx i)).flatMap word)
def Ys (M : ℕ) : List ℕ := (List.range M).flatMap (fun i => (unitOf (sx i)).flatMap sigma)

theorem sx_zero : sx 0 = none := rfl

theorem sx_one : sx 1 = some s1 := by
  have := TreeSeq.gen_getElem? chP_root chP_ne_nil 1 1 (by simp [TreeSeq.gen, chP])
  simp [TreeSeq.gen, chP] at this
  exact this.symm

theorem Yw_succ (M : ℕ) : Yw (M + 1) = Yw M ++ (unitOf (sx M)).flatMap word := by
  simp [Yw, List.range_succ, List.flatMap_append]

theorem Ys_succ (M : ℕ) : Ys (M + 1) = Ys M ++ (unitOf (sx M)).flatMap sigma := by
  simp [Ys, List.range_succ, List.flatMap_append]

theorem toks_sx (i : ℕ) (m : List ℕ) :
    toks ((unitOf (sx i)).flatMap word ++ m) = unitOf (sx i) ++ toks m := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [sx_zero]; exact toks_AC m
  · obtain ⟨s, hs, hu, _⟩ := sig_state i hi
    rw [show sx i = some s from hs]
    exact toks_unit s.1 hu m

theorem toks_Yw : ∀ M (m : List ℕ),
    toks (Yw M ++ m) = (List.range M).flatMap (fun i => unitOf (sx i)) ++ toks m
  | 0, m => by simp [Yw]
  | M + 1, m => by
    rw [Yw_succ, List.append_assoc, toks_Yw M, toks_sx, List.range_succ, List.flatMap_append]
    simp

theorem step_Yw (M : ℕ) : step (Yw M) = Ys M := by
  rw [step_eq_flatMap, show Yw M = Yw M ++ [] from (List.append_nil _).symm, toks_Yw]
  simp only [toks, List.append_nil, Ys, List.flatMap_assoc]

theorem cx_succ (M : ℕ) : cx (M + 1) = cx M + (chP (sx M)).length := by
  simp [cx, TreeSeq.cnt, Finset.sum_range_succ, sx]

theorem Yw_cx (M : ℕ) : Yw (cx (M + 1)) =
    Yw (cx M) ++ ((chP (sx M)).map unitOf).flatMap (fun u => u.flatMap word) := by
  rw [cx_succ, Yw, List.range_add, List.flatMap_append, ← Yw]
  congr 1
  have hK := TreeSeq.ch_sig chP_root chP_ne_nil M
  rw [show TreeSeq.sig chP none M = sx M from rfl] at hK
  conv_rhs => rw [hK]
  rw [List.range'_eq_map_range, List.map_map, List.map_map, List.flatMap_map, List.flatMap_map]
  rfl

/-- Les unités des enfants de σ M (M ≥ 1) sont les `kids` de son unité. -/
theorem kids_sx (M : ℕ) (hM : 1 ≤ M) :
    (chP (sx M)).map unitOf = kids (unitOf (sx M)) ((unitOf (sx (M + 1))).head?.getD .A) := by
  obtain ⟨s, hs, _, hctx⟩ := sig_state M hM
  rw [show sx M = some s from hs]
  simp only [chP, List.map_map, children]
  have : (unitOf ∘ some : State → List Tok) = Prod.fst := rfl
  rw [this, attach_map_fst, hctx, ctx_headD]
  rfl

theorem flatMap_flatMap_word (L : List (List Tok)) :
    L.flatMap (fun u => u.flatMap word) = L.flatten.flatMap word := by
  induction L with
  | nil => rfl
  | cons u L ih => simp [ih, List.flatMap_append]

/-- **Lemme clé** : l'image par σ des M premières unités, complétée par l'entrée de la suivante,
est le mot des c(M) premières unités. -/
theorem Yw_cx_eq : ∀ M, 1 ≤ M → Yw (cx M) =
    Ys M ++ ((unitOf (sx M)).flatMap sigma).take (entry (unitOf (sx M)))
  | 0, h => absurd h (by norm_num)
  | 1, _ => by
    have h1 : cx 1 = 2 := by rw [cx_succ]; simp [cx, TreeSeq.cnt, sx_zero, chP]
    rw [h1, sx_one]
    simp only [Yw, Ys, List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, sx_zero]
    rfl
  | M + 2, _ => by
    have ih := Yw_cx_eq (M + 1) (by omega)
    obtain ⟨s, hs, hu, _⟩ := sig_state (M + 1) (by omega)
    obtain ⟨s', hs', hu', _⟩ := sig_state (M + 2) (by omega)
    rw [Yw_cx, ih, kids_sx (M + 1) (by omega), Ys_succ (M + 1), flatMap_flatMap_word,
      List.append_assoc, List.append_assoc]
    congr 1
    rw [kids_flatten]
    rw [show sx (M + 1) = some s from hs, show sx (M + 2) = some s' from hs']
    exact unit_word s.1 s'.1 hu.1 hu'.1

/-! ## x est le mot de l'arbre -/

theorem cx_ge (M : ℕ) (hM : 1 ≤ M) : 1 ≤ cx M := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [cx_succ]
    rcases Nat.eq_zero_or_pos M with rfl | hM0
    · simp [sx_zero, chP]
    · have := ih hM0; omega

theorem Yw_mono {M N : ℕ} (h : M ≤ N) : Yw M <+: Yw N := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => rw [Yw_succ]; exact ih.trans (List.prefix_append _ _)

/-- Les préfixes `pre k` du point fixe sont des préfixes du mot de l'arbre. -/
theorem pre_Yw : ∀ k, ∃ M, 1 ≤ M ∧ pre k <+: Yw M
  | 0 => ⟨1, le_rfl, ⟨[1, 0], by simp [pre, Yw, sx_zero, unitOf, word]⟩⟩
  | k + 1 => by
    obtain ⟨M, hM, hp⟩ := pre_Yw k
    refine ⟨cx M, cx_ge M hM, ?_⟩
    have h1 := dropLast_step_prefix hp
    rw [step_Yw] at h1
    rw [Yw_cx_eq M hM]
    exact h1.trans (List.prefix_append _ _)

/-- **x coïncide avec le mot de l'arbre.** -/
theorem Yw_xfix (M i : ℕ) (hi : i < (Yw M).length) : (Yw M)[i]? = some (xfix i) := by
  obtain ⟨M', _, hp⟩ := pre_Yw i
  have hpi : i < (pre i).length := by have := pre_length i; omega
  rw [prefix_getElem? (Yw_mono (le_max_left M M')) hi,
    ← prefix_getElem? ((hp.trans (Yw_mono (le_max_right M M')))) hpi]
  exact xfix_eq hpi

theorem count_of_prefix (x : ℕ → ℕ) (L : List ℕ) (hL : ∀ i < L.length, L[i]? = some (x i)) :
    ∀ n ≤ L.length, Nat.count (fun i => x i = 1) n = (L.take n).count 1
  | 0, _ => by simp
  | n + 1, hn => by
    rw [Nat.count_succ, count_of_prefix x L hL n (by omega), List.take_succ,
      List.getElem?_eq_getElem (by omega : n < L.length), List.count_append]
    have := hL n (by omega)
    rw [List.getElem?_eq_getElem (by omega : n < L.length)] at this
    have hx : L[n] = x n := Option.some.inj this
    by_cases h1 : x n = 1 <;> simp [hx, h1]

/-- Longueur et nombre de 1 du mot d'un sommet. -/
def lenX (s : Option State) : ℕ := ((unitOf s).flatMap word).length
def oneX (s : Option State) : ℕ := ((unitOf s).flatMap word).count 1

theorem sum_lenX (M : ℕ) : ∑ i ∈ Finset.range M, lenX (sx i) = (Yw M).length := by
  induction M with
  | zero => simp [Yw]
  | succ M ih => rw [Finset.sum_range_succ, ih, Yw_succ, List.length_append]; rfl

theorem sum_oneX (M : ℕ) : ∑ i ∈ Finset.range M, oneX (sx i) = (Yw M).count 1 := by
  induction M with
  | zero => simp [Yw]
  | succ M ih => rw [Finset.sum_range_succ, ih, Yw_succ, List.count_append]; rfl

/-- **Identité de comptage** (hypothèse `hcount` de `Glue`). -/
theorem hcount_x (M : ℕ) :
    Nat.count (fun i => xfix i = 1) (∑ i ∈ Finset.range M, lenX (sx i)) =
      ∑ i ∈ Finset.range M, oneX (sx i) := by
  rw [sum_lenX, sum_oneX, count_of_prefix xfix (Yw M) (fun i hi => Yw_xfix M i hi) _ le_rfl,
    List.take_length]

end OMA.S_oeis_a289176


-- ===== R2.lean =====

/-!
# OEIS A289176 — R2 : coordonnées des états et vues

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

À compiler après `Blocks.lean` (même espace de noms) :
`bash scripts/lean_bundle.sh <sortie> Blocks.lean R2.lean -- …`.
-/

namespace OMA.S_oeis_a289176

theorem runsAux_O (x : ℕ) (r : List Tok) (cur : ℕ) (acc : List ℕ) :
    runsAux (.O x :: r) cur acc = runsAux r (cur + 1) acc := rfl

theorem runsAux_rep (l : List Tok) : ∀ (n cur : ℕ) (acc : List ℕ),
    runsAux (List.replicate n (.O 1) ++ l) cur acc = runsAux l (cur + n) acc
  | 0, cur, acc => by simp
  | n + 1, cur, acc => by
    rw [List.replicate_succ, List.cons_append, runsAux_O, runsAux_rep l n (cur + 1) acc]
    congr 1; omega

theorem runsAux_chain : ∀ (rs : List ℕ) (cur : ℕ) (acc : List ℕ),
    runsAux (chainT (rs ++ [0])) cur acc = acc.reverse ++ cur :: rs ++ [0]
  | [], cur, acc => by simp [chainT, runsAux]
  | r :: rs, cur, acc => by
    simp only [List.cons_append, chainT, runsAux]
    rw [runsAux_rep, runsAux_chain rs]
    simp

theorem takeWhile_mkU (a : List Tok) (ha : ∀ t ∈ a, isAB t = true) (p : ℕ) (rs : List ℕ) :
    (mkU a p rs).takeWhile isAB = a ∧
      (mkU a p rs).dropWhile isAB = List.replicate p (.O 1) ++ chainT (rs ++ [0]) := by
  have hnext : ((List.replicate p (Tok.O 1) ++ chainT (rs ++ [0])).takeWhile isAB = []) ∧
      ((List.replicate p (Tok.O 1) ++ chainT (rs ++ [0])).dropWhile isAB =
        List.replicate p (.O 1) ++ chainT (rs ++ [0])) := by
    rcases p with _ | p
    · rcases rs with _ | ⟨r, rs⟩ <;> simp [chainT, isAB]
    · simp [List.replicate_succ, isAB]
  unfold mkU
  rw [List.append_assoc]
  induction a with
  | nil => simpa using hnext
  | cons t a ih =>
    have ht := ha t (by simp)
    have ih := ih (fun u hu => ha u (by simp [hu]))
    simp [List.takeWhile_cons, List.dropWhile_cons, ht, ih]

/-- **Vue d'un état en coordonnées** : α(mkU a p rs, R) = viewOf a p rs R. -/
theorem alpha_mkU (a : List Tok) (ha : ∀ t ∈ a, isAB t = true) (p : ℕ) (rs : List ℕ)
    (R : List Tok × ℕ) : alpha (mkU a p rs, R) = viewOf a p rs R := by
  obtain ⟨h1, h2⟩ := takeWhile_mkU a ha p rs
  have hr : runsAux (List.replicate p (.O 1) ++ chainT (rs ++ [0])) 0 [] = p :: rs ++ [0] := by
    rw [runsAux_rep, runsAux_chain]; simp
  simp only [alpha, h1, h2, hr]
  simp

/-! ## Définitions communes : contexte de l'héritier, vues des pièces -/

def clR (R : List Tok × ℕ) : List Tok × ℕ := (R.1, cl R.2)

/-- Contexte fourni par une unité mkU aW pH rs (aW non vide, sur {A, B}). -/
def ctxM (aW : List Tok) (pH : ℕ) : List Tok × ℕ :=
  if 2 ≤ aW.length then (aW.take 2, 0)
  else if aW = [.A] then ([.A, if pH = 0 then .C else .O 1], 0)
  else if pH = 0 then ([.B, .C], 0) else ([.B, .O 1], pH)

def heirP (c m : ℕ) : ℕ := if c = 0 then m else 0

def heirRs (c m : ℕ) (rs2 : List ℕ) : List ℕ :=
  if c = 0 then rs2 else List.replicate (c - 1) 0 ++ m :: rs2

/-- Vues des pièces concrètes (toutes de la forme aw C^cc), la dernière recevant le contexte cx. -/
def initViews (init : List (List Tok)) (cx : List Tok × ℕ) : List View :=
  (init.zip ((init.drop 1).map (fun w => (w.take 2, 0)) ++ [cx])).map fun wc =>
    ⟨wc.1.takeWhile isAB, 0, false,
      List.replicate (wc.1.length - (wc.1.takeWhile isAB).length - 1) 0, wc.2⟩

def pieceOK (w : List Tok) : Bool :=
  let aw := w.takeWhile isAB
  let cc := w.length - aw.length
  w == aw ++ List.replicate cc .C && 1 ≤ cc && cc ≤ 7

def initOK (init : List (List Tok)) : Bool :=
  init.all pieceOK && (init.drop 1).all (fun w => ctx w == (w.take 2, 0))

/-! ## Lemmes concrets -/

theorem chainT_zeros : ∀ j : ℕ, chainT (List.replicate j 0 ++ [0]) = List.replicate (j + 1) .C
  | 0 => rfl
  | j + 1 => by
    rw [List.replicate_succ, List.cons_append, chainT, chainT_zeros j]
    simp [List.replicate_succ]

theorem chainT_rep_append (l : List ℕ) : ∀ j : ℕ,
    chainT (List.replicate j 0 ++ l) = List.replicate j .C ++ chainT l
  | 0 => rfl
  | j + 1 => by
    rw [List.replicate_succ, List.cons_append, chainT, chainT_rep_append l j]
    simp [List.replicate_succ]

theorem cl_zero : cl 0 = 0 := rfl

theorem cl_cl (x : ℕ) : cl (cl x) = cl x := by simp [cl, PP]

theorem alpha_clR (s : State) : alpha (s.1, clR s.2) = alpha s := by
  simp [alpha, viewOf, clR, cl_cl]

theorem pieceOK_spec (w : List Tok) (h : pieceOK w = true) :
    w = w.takeWhile isAB ++ List.replicate (w.length - (w.takeWhile isAB).length) .C ∧
      1 ≤ w.length - (w.takeWhile isAB).length ∧ w.length - (w.takeWhile isAB).length ≤ 7 := by
  simp only [pieceOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem takeWhile_all (w : List Tok) : ∀ t ∈ w.takeWhile isAB, isAB t = true := by
  intro t ht
  exact List.mem_takeWhile_imp ht

theorem alpha_piece (w : List Tok) (hw : pieceOK w = true) (cx : List Tok × ℕ) :
    alpha (w, cx) = ⟨w.takeWhile isAB, 0, false,
      List.replicate (w.length - (w.takeWhile isAB).length - 1) 0, clR cx⟩ := by
  obtain ⟨h1, h2, h3⟩ := pieceOK_spec w hw
  set aw := w.takeWhile isAB
  set cc := w.length - aw.length
  have hw' : w = mkU aw 0 (List.replicate (cc - 1) 0) := by
    rw [mkU, chainT_zeros, show cc - 1 + 1 = cc by omega]
    simpa using h1
  rw [hw', alpha_mkU aw (takeWhile_all w) 0 _ cx]
  simp only [viewOf, chainV, List.length_replicate, clR, cl_zero]
  rw [if_pos (by simp [PP]; omega)]

theorem attach_snoc (R : List Tok × ℕ) (h : List Tok) : ∀ init : List (List Tok),
    attach (init ++ [h]) R = init.zip ((init.drop 1).map ctx ++ [ctx h]) ++ [(h, R)]
  | [] => rfl
  | [w] => by simp [attach]
  | w :: w2 :: ws => by
    have ih := attach_snoc R h (w2 :: ws)
    simp only [List.cons_append] at ih ⊢
    rw [attach, ih]
    simp

theorem initViews_spec (cx : List Tok × ℕ) : ∀ init : List (List Tok), initOK init = true →
    (init.zip ((init.drop 1).map ctx ++ [cx])).map alpha = initViews init (clR cx)
  | [] => fun _ => rfl
  | [w] => fun h => by
    have hw : pieceOK w = true := by simp [initOK] at h; exact h
    simp [initViews, alpha_piece w hw]
  | w :: w2 :: ws => fun h => by
    have hw : pieceOK w = true := by simp [initOK] at h; exact h.1.1
    have hc2 : ctx w2 = (w2.take 2, 0) := by simp [initOK] at h; exact h.2.1
    have h' : initOK (w2 :: ws) = true := by
      simp only [initOK, List.all_cons, Bool.and_eq_true, List.drop_succ_cons, List.drop_zero] at h ⊢
      refine ⟨⟨h.1.2.1, h.1.2.2⟩, ?_⟩
      rcases ws with _ | ⟨w3, ws⟩
      · simp
      · simp only [List.drop_succ_cons, List.drop_zero, List.all_cons, Bool.and_eq_true] at h ⊢
        exact h.2.2
    have ih := initViews_spec cx (w2 :: ws) h'
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.cons_append,
      List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [ih, alpha_piece w hw, hc2]
    simp [initViews, clR, cl_zero]

theorem ctx_mkU (aW : List Tok) (hne : aW ≠ []) (hab : ∀ t ∈ aW, isAB t = true) (pH : ℕ)
    (rs : List ℕ) : ctx (mkU aW pH rs) = ctxM aW pH := by
  obtain ⟨z, hz⟩ := chainT_cons rs
  rcases aW with _ | ⟨t1, _ | ⟨t2, r⟩⟩
  · exact absurd rfl hne
  · have ht1 := hab t1 (by simp)
    rcases pH with _ | pH
    · cases t1 <;> simp_all [mkU, ctx, ctxM, isAB]
    · cases t1 <;> simp_all [mkU, ctx, ctxM, isAB, List.replicate_succ]
      have := dRun_replicate z (pH + 1)
      simpa [List.replicate_succ] using this
  · have ht2 := hab t2 (by simp)
    cases t1 <;> cases t2 <;> simp_all [mkU, ctx, ctxM, isAB]

theorem heir_eq (aW : List Tok) (c m : ℕ) (rs2 : List ℕ) :
    aW ++ List.replicate c .C ++ mkTail m rs2 = mkU aW (heirP c m) (heirRs c m rs2) := by
  rcases c with _ | c
  · simp [heirP, heirRs, mkTail, mkU]
  · simp only [heirP, heirRs, mkTail, mkU, if_neg (Nat.succ_ne_zero c), Nat.add_sub_cancel,
      List.replicate_zero, List.append_nil, List.append_assoc, List.cons_append,
      chainT_rep_append, chainT]
    simp [List.replicate_succ']

/-- **Enfants d'un état mkU a p rs** : pièces concrètes, puis l'héritier. -/
theorem children_eq (a : List Tok) (ha : a.head? = some .A ∨ a.head? = some .B)
    (hg : ∀ t ∈ a, Good t) (p : ℕ) (rs : List ℕ) (R : List Tok × ℕ)
    (hn : R.1.headD .A = .A ∨ R.1.headD .A = .B) (X : List Tok) (k : ℕ)
    (hX : aOut a (if p = 0 then 0 else 1) = (X, k)) (pre : List Tok) (m : ℕ) (rs2 : List ℕ)
    (hy : ytri k p rs (fl (R.1.headD .A)) = (pre, m, rs2))
    (init : List (List Tok)) (aW : List Tok) (c : ℕ)
    (hW : units (X ++ pre) = init ++ [aW ++ List.replicate c .C]) :
    children (mkU a p rs, R) =
      init.zip ((init.drop 1).map ctx ++ [ctx (mkU aW (heirP c m) (heirRs c m rs2))]) ++
        [(mkU aW (heirP c m) (heirRs c m rs2), nextCtx R)] := by
  obtain ⟨init', last', h1, h2⟩ := kids_mkU a ha hg p rs _ hn
  rw [hX] at h1 h2
  simp only [hy] at h1 h2
  rw [hW] at h1
  obtain ⟨e1, e2⟩ := List.append_inj' h1.symm rfl
  simp only [List.cons.injEq, and_true] at e2
  subst e1; subst e2
  simp only [children]
  rw [h2, attach_snoc, heir_eq]

/-- **Vues des enfants d'un état mkU a p rs** (partie concrète de (H)). -/
theorem children_views (a : List Tok) (ha : a.head? = some .A ∨ a.head? = some .B)
    (hg : ∀ t ∈ a, Good t) (p : ℕ) (rs : List ℕ) (R : List Tok × ℕ)
    (hn : R.1.headD .A = .A ∨ R.1.headD .A = .B) (X : List Tok) (k : ℕ)
    (hX : aOut a (if p = 0 then 0 else 1) = (X, k)) (pre : List Tok) (m : ℕ) (rs2 : List ℕ)
    (hy : ytri k p rs (fl (R.1.headD .A)) = (pre, m, rs2))
    (init : List (List Tok)) (aW : List Tok) (c : ℕ)
    (hW : units (X ++ pre) = init ++ [aW ++ List.replicate c .C])
    (hinit : initOK init = true) (haW : aW ≠ []) (hab : ∀ t ∈ aW, isAB t = true) :
    (children (mkU a p rs, R)).map alpha =
      initViews init (clR (ctxM aW (heirP c m))) ++
        [viewOf aW (heirP c m) (heirRs c m rs2) (nextCtx R)] := by
  rw [children_eq a ha hg p rs R hn X k hX pre m rs2 hy init aW c hW, List.map_append,
    initViews_spec _ _ hinit, ctx_mkU aW haW hab]
  simp [alpha_mkU aW hab]

/-! ## Vues symboliques factorisées (`vkidsG`, même calcul que `vkidsF`) -/

def vkPs (A : View) : List ℕ := if A.p = PP + 1 then [PP + 1, PP + 2, PP + 3] else [A.p]

def vkQs (A : View) : List ℕ :=
  if A.R.1 = [.B, .O 1] ∧ A.R.2 = PP + 1 then [PP + 1, PP + 2, PP + 3] else [A.R.2]

/-- (préfixe, m, chaîne) symboliques : miroir de `ytri` sur la vue. -/
def vkY (A : View) (p k f : ℕ) : List Tok × ℕ × (Bool × List ℕ) :=
  if 2 ≤ p + (1 - k) then
    ([], cl (p - 1 - k), if A.lg then (true, [PP + 1]) else (false, A.rs.map (· + 1) ++ [1 + f]))
  else
    let plus := decide (k = 1 ∧ p = 0)
    let pre := if plus then [] else [Tok.B]
    if A.lg then
      let lc := if p = 0 then A.rs.headD (PP + 1) else PP + 1
      (pre, cl (if plus then lc + 1 else lc), (true, [PP + 1]))
    else
      match A.rs with
      | [] => (pre, if plus then 1 + f else f, (false, []))
      | r :: rs' => (pre, if plus then r + 1 else r, (false, rs'.map (· + 1) ++ [1 + f]))

def vkW (A : View) (p : ℕ) : List (List Tok) :=
  units ((aOut A.a (if p = 0 then 0 else 1)).1 ++
    (vkY A p (aOut A.a (if p = 0 then 0 else 1)).2 (fl (A.R.1.headD .A))).1)

/-- Vues des enfants pour un choix (p, q) de représentants. -/
def vkOne (A : View) (p q : ℕ) : List View :=
  let k := (aOut A.a (if p = 0 then 0 else 1)).2
  let y := vkY A p k (fl (A.R.1.headD .A))
  let W := vkW A p
  let last := W.getLast?.getD []
  let aW := last.takeWhile isAB
  let c := last.length - aW.length
  let pH := heirP c y.2.1
  let rsH : Bool × List ℕ :=
    if c = 0 then y.2.2
    else if y.2.2.1 then (true, [if 2 ≤ c then 0 else cl y.2.1])
    else (false, heirRs c y.2.1 y.2.2.2)
  let chH : Bool × List ℕ :=
    if rsH.1 then (true, if pH = 0 then rsH.2 else []) else chainV pH rsH.2
  initViews W.dropLast (clR (ctxM aW pH)) ++
    [⟨aW, cl pH, chH.1, chH.2, clR (nextCtx (A.R.1, q))⟩]

def vkidsG (A : View) : List (List View) :=
  (vkPs A).flatMap fun p => (vkQs A).map fun q => vkOne A p q

/-- Invariant des chaînes longues : plages non gauches ≥ min(L − i, 7), plage gauche ≥ 7 si p ≥ 1. -/
def Ic (p : ℕ) (rs : List ℕ) : Prop :=
  7 ≤ rs.length → (∀ i, 1 ≤ i → i < rs.length → min (rs.length - i) 7 ≤ rs.getD i 0) ∧
    (1 ≤ p → 7 ≤ rs.headD 0)

def IcB (p : ℕ) (rs : List ℕ) : Bool :=
  decide (rs.length < 7) ||
    ((List.range rs.length).all (fun i => i == 0 || decide (min (rs.length - i) 7 ≤ rs.getD i 0)) &&
      (p == 0 || decide (7 ≤ rs.headD 0)))

def twoOK (two : List Tok) : Bool :=
  [[Tok.A, .A], [.A, .B], [.A, .C], [.A, .O 1], [.B, .A], [.B, .B], [.B, .C], [.B, .O 1]].contains two

/-- Contrôle fini d'une vue : formes des pièces, insertions, invariant des chaînes. -/
def chkV (A : View) : Bool :=
  (A.a.head? == some .A || A.a.head? == some .B) && A.a.all isAB && twoOK A.R.1 &&
  (vkPs A).all fun p =>
    let k := (aOut A.a (if p = 0 then 0 else 1)).2
    let y := vkY A p k (fl (A.R.1.headD .A))
    let W := vkW A p
    let last := W.getLast?.getD []
    let aW := last.takeWhile isAB
    let c := last.length - aW.length
    W != [] && initOK W.dropLast && last == aW ++ List.replicate c .C && aW != [] &&
      (!A.lg || c == 0) && (A.lg || c == 0 || decide (y.2.1 ≤ PP)) &&
      (A.lg || IcB (heirP c y.2.1) (heirRs c y.2.1 y.2.2.2))

/-! ## Représentants et comparaison avec `vkOne` -/

def repP (p : ℕ) : ℕ := if p ≤ PP then p else min p (PP + 3)

def repQ (two : List Tok) (q : ℕ) : ℕ :=
  if two = [.B, .O 1] ∧ PP + 1 ≤ q then min q (PP + 3) else cl q

theorem repP_mem (p : ℕ) (A : View) (hA : A.p = cl p) : repP p ∈ vkPs A := by
  unfold vkPs repP
  rw [hA]
  by_cases hp : p ≤ PP
  · have h : cl p = p := by simp [cl, PP] at hp ⊢; omega
    rw [h, if_pos hp, if_neg (by simp [PP] at hp ⊢; omega)]; simp
  · have h : cl p = PP + 1 := by simp [cl, PP] at hp ⊢; omega
    rw [h, if_neg hp, if_pos rfl]; simp [PP] at hp ⊢; omega

theorem repQ_mem (R : List Tok × ℕ) (A : View) (hA : A.R = clR R) : repQ R.1 R.2 ∈ vkQs A := by
  have e : vkQs A = if R.1 = [.B, .O 1] ∧ cl R.2 = PP + 1 then [PP + 1, PP + 2, PP + 3]
      else [cl R.2] := by
    unfold vkQs; rw [hA]; rfl
  rw [e]; unfold repQ
  by_cases h2 : R.1 = [.B, .O 1] ∧ PP + 1 ≤ R.2
  · have h1 : R.1 = [.B, .O 1] ∧ cl R.2 = PP + 1 := ⟨h2.1, by simp [cl, PP] at h2 ⊢; omega⟩
    rw [if_pos h1, if_pos h2]; simp [PP] at h2 ⊢; omega
  · rw [if_neg h2]
    by_cases h1 : R.1 = [.B, .O 1] ∧ cl R.2 = PP + 1
    · exfalso; apply h2; refine ⟨h1.1, ?_⟩; have := h1.2; simp [cl, PP] at this ⊢; omega
    · rw [if_neg h1]; simp

theorem repP_branch (p k : ℕ) : 2 ≤ repP p + (1 - k) ↔ 2 ≤ p + (1 - k) := by
  unfold repP PP; split_ifs <;> omega

theorem repP_eq_zero (p : ℕ) : (if repP p = 0 then 0 else 1) = (if p = 0 then 0 else 1) := by
  unfold repP PP; split_ifs <;> omega

theorem cl_sub_repP (p k : ℕ) (hk : k ≤ 1) : cl (repP p - 1 - k) = cl (p - 1 - k) := by
  unfold repP cl PP; split_ifs <;> omega

theorem nextCtx_BD (q : ℕ) (hq : 3 ≤ q) : nextCtx ([.B, .O 1], q) = ([.B, .O 1], q - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, q = j + 3 := ⟨q - 3, by omega⟩
  rfl

theorem nextCtx_rep (two : List Tok) (h : twoOK two = true) (q : ℕ) :
    clR (nextCtx (two, q)) = clR (nextCtx (two, repQ two q)) := by
  have h' : two = [.A, .A] ∨ two = [.A, .B] ∨ two = [.A, .C] ∨ two = [.A, .O 1] ∨
      two = [.B, .A] ∨ two = [.B, .B] ∨ two = [.B, .C] ∨ two = [.B, .O 1] := by
    simpa [twoOK] using h
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  unfold repQ
  by_cases hq : PP + 1 ≤ q
  · rw [if_pos ⟨rfl, hq⟩, nextCtx_BD q (by simp [PP] at hq; omega),
      nextCtx_BD _ (by simp [PP] at hq ⊢; omega)]
    simp [clR, cl, PP]; omega
  · rw [if_neg (fun h => hq h.2), show cl q = q by simp [cl, PP] at hq ⊢; omega]

theorem clR_ctxM (aW : List Tok) (x y : ℕ) (h : cl x = cl y) :
    clR (ctxM aW x) = clR (ctxM aW y) := by
  have h0 : x = 0 ↔ y = 0 := by simp [cl, PP] at h; omega
  unfold ctxM
  by_cases hx : x = 0
  · have hy : y = 0 := h0.mp hx
    subst hx; subst hy; rfl
  · have hy : y ≠ 0 := fun e => hx (h0.mpr e)
    simp only [hx, hy, if_false]
    split_ifs <;> simp [clR, h]

theorem cl_heirP (c x y : ℕ) (h : cl x = cl y) : cl (heirP c x) = cl (heirP c y) := by
  unfold heirP; split_ifs <;> simp [h]

theorem chainV_congr (x y : ℕ) (h : x = 0 ↔ y = 0) (l : List ℕ) : chainV x l = chainV y l := by
  unfold chainV
  by_cases hx : x = 0
  · simp [hx, h.mp hx]
  · have hy : y ≠ 0 := fun e => hx (h.mpr e)
    simp [hx, hy]

theorem cl_eq_zero {x y : ℕ} (h : cl x = cl y) : x = 0 ↔ y = 0 := by
  simp [cl, PP] at h; omega

theorem getD_shift (x : ℕ) : ∀ (l : List ℕ) (i : ℕ), (l.map (· + 1) ++ [x]).getD i 0 =
    if i < l.length then l.getD i 0 + 1 else if i = l.length then x else 0
  | [], i => by cases i <;> simp
  | h :: t, 0 => by simp
  | h :: t, j + 1 => by
    have := getD_shift x t j
    simp only [List.map_cons, List.cons_append, List.getD_cons_succ, List.length_cons] at this ⊢
    rw [this]
    split_ifs <;> omega

theorem Ic_shift (p f : ℕ) (rs : List ℕ) (hI : Ic p rs) (hL : 7 ≤ rs.length) (hp : 1 ≤ p) (m : ℕ) :
    7 ≤ (rs.map (· + 1) ++ [1 + f]).length ∧ 7 ≤ (rs.map (· + 1) ++ [1 + f]).headD 0 ∧
      Ic m (rs.map (· + 1) ++ [1 + f]) := by
  obtain ⟨hI1, hI2⟩ := hI hL
  have hh := hI2 hp
  have hhead : 7 ≤ (rs.map (· + 1) ++ [1 + f]).headD 0 := by
    rcases rs with _ | ⟨r, rs'⟩
    · simp at hL
    · simp at hh ⊢; omega
  refine ⟨by simp; omega, hhead, fun _ => ⟨fun i hi1 hi2 => ?_, fun _ => hhead⟩⟩
  simp only [List.length_append, List.length_map, List.length_singleton] at hi2
  rw [getD_shift]; simp only [List.length_append, List.length_map, List.length_singleton]
  split_ifs with h1 h2
  · have := hI1 i hi1 h1; omega
  · omega
  · omega

theorem Ic_tail (f : ℕ) (r : ℕ) (rs' : List ℕ) (p : ℕ) (hI : Ic p (r :: rs'))
    (hL : 7 ≤ (r :: rs').length) (m : ℕ) :
    7 ≤ (rs'.map (· + 1) ++ [1 + f]).length ∧ 7 ≤ (rs'.map (· + 1) ++ [1 + f]).headD 0 ∧
      Ic m (rs'.map (· + 1) ++ [1 + f]) := by
  obtain ⟨hI1, -⟩ := hI hL
  simp only [List.length_cons] at hL hI1
  have hrs' : rs' ≠ [] := by rintro rfl; simp at hL
  have h1 := hI1 1 le_rfl (by omega)
  rw [show (r :: rs').getD 1 0 = rs'.getD 0 0 from rfl] at h1
  have hhead : (rs'.map (· + 1) ++ [1 + f]).headD 0 = rs'.getD 0 0 + 1 := by
    rcases rs' with _ | ⟨r1, rs''⟩
    · exact absurd rfl hrs'
    · simp
  refine ⟨by simp; omega, by rw [hhead]; omega,
    fun _ => ⟨fun i hi1 hi2 => ?_, fun _ => by rw [hhead]; omega⟩⟩
  simp only [List.length_append, List.length_map, List.length_singleton] at hi2
  rw [getD_shift]; simp only [List.length_append, List.length_map, List.length_singleton]
  split_ifs with h2 h3
  · have := hI1 (i + 1) (by omega) (by omega)
    simp only [List.getD_cons_succ] at this
    omega
  · omega
  · omega

/-- Chaîne longue : l'image garde une chaîne longue, de plage gauche ≥ 7, et l'invariant. -/
theorem ytri_long (k p : ℕ) (rs : List ℕ) (f : ℕ) (hL : 7 ≤ rs.length) (hI : Ic p rs) :
    7 ≤ (ytri k p rs f).2.2.length ∧ 7 ≤ (ytri k p rs f).2.2.headD 0 ∧
      Ic (ytri k p rs f).2.1 (ytri k p rs f).2.2 := by
  unfold ytri
  by_cases hN : 2 ≤ p + (1 - k)
  · rw [if_pos hN]; exact Ic_shift p f rs hI hL (by omega) _
  · rw [if_neg hN]
    obtain ⟨r, rs', rfl⟩ : ∃ r rs', rs = r :: rs' := by
      rcases rs with _ | ⟨r, rs'⟩
      · simp at hL
      · exact ⟨r, rs', rfl⟩
    split_ifs <;> exact Ic_tail f r rs' p hI hL _

theorem viewOf_lg (a : List Tok) (p : ℕ) (rs : List ℕ) (R : List Tok × ℕ) :
    (viewOf a p rs R).lg = decide (7 ≤ rs.length) := by
  show (chainV p rs).1 = _
  by_cases h : 7 ≤ rs.length
  · have h' : ¬ rs.length + 1 ≤ PP + 1 := by simp [PP]; omega
    simp only [chainV, if_neg h']; simp [h]
  · have h' : rs.length + 1 ≤ PP + 1 := by simp [PP]; omega
    simp only [chainV, if_pos h']; simp [h]

theorem viewOf_rs (a : List Tok) (p : ℕ) (rs : List ℕ) (R : List Tok × ℕ) :
    (viewOf a p rs R).rs = if 7 ≤ rs.length then (if p = 0 then [cl (rs.headD 0)] else []) else rs := by
  show (chainV p rs).2 = _
  by_cases h : 7 ≤ rs.length
  · have h' : ¬ rs.length + 1 ≤ PP + 1 := by simp [PP]; omega
    simp only [chainV, if_neg h', if_pos h]
  · have h' : rs.length + 1 ≤ PP + 1 := by simp [PP]; omega
    simp only [chainV, if_pos h', if_neg h]

/-- Lien entre `vkY` (vue, représentant de p) et `ytri` (état concret). -/
theorem vkY_ytri (A : View) (p : ℕ) (rs : List ℕ) (k f : ℕ) (hk : k ≤ 1) (hI : Ic p rs)
    (hlg : A.lg = decide (7 ≤ rs.length))
    (hrs : A.rs = if 7 ≤ rs.length then (if p = 0 then [cl (rs.headD 0)] else []) else rs) :
    (vkY A (repP p) k f).1 = (ytri k p rs f).1 ∧
    cl (ytri k p rs f).2.1 = cl (vkY A (repP p) k f).2.1 ∧
    (rs.length ≤ 6 → (vkY A (repP p) k f).2.2 = (false, (ytri k p rs f).2.2)) ∧
    (7 ≤ rs.length → (vkY A (repP p) k f).2.2 = (true, [PP + 1])) := by
  by_cases hN : 2 ≤ p + (1 - k)
  · have hN' := (repP_branch p k).mpr hN
    by_cases hL : 7 ≤ rs.length
    · have h1 : A.lg = true := by simp [hlg, hL]
      simp only [vkY, ytri, if_pos hN, if_pos hN', h1, if_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
        first | trivial | rfl | (rw [cl_cl, cl_sub_repP p k hk]) | omega
    · have h1 : A.lg = false := by simp [hlg, hL]
      have h2 : A.rs = rs := by simp [hrs, hL]
      simp only [vkY, ytri, if_pos hN, if_pos hN', h1, h2, Bool.false_eq_true, if_false]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
        first | trivial | rfl | (rw [cl_cl, cl_sub_repP p k hk]) | omega
  · have hp : p ≤ 1 := by omega
    have hr : repP p = p := by unfold repP PP; split_ifs <;> omega
    rw [hr]
    by_cases hL : 7 ≤ rs.length
    · have h1 : A.lg = true := by simp [hlg, hL]
      have h2 : A.rs = if p = 0 then [cl (rs.headD 0)] else [] := by simp [hrs, hL]
      obtain ⟨r, rs', rfl⟩ : ∃ r rs', rs = r :: rs' := by
        rcases rs with _ | ⟨r, rs'⟩
        · simp at hL
        · exact ⟨r, rs', rfl⟩
      have h7 : 1 ≤ p → 7 ≤ r := fun hp1 => by
        have := (hI hL).2 hp1; simpa using this
      simp only [vkY, ytri, if_neg hN, h1, h2, if_true]
      refine ⟨?_, ?_, fun h => absurd h (by omega), fun _ => by first | trivial | rfl⟩
      · split_ifs <;> simp_all
      · by_cases hp0 : p = 0
        · subst hp0; split_ifs <;> simp_all [cl, PP] <;> omega
        · have := h7 (by omega)
          split_ifs <;> simp_all [cl, PP] <;> omega
    · have h1 : A.lg = false := by simp [hlg, hL]
      have h2 : A.rs = rs := by simp [hrs, hL]
      simp only [vkY, ytri, if_neg hN, h1, h2, Bool.false_eq_true, if_false]
      refine ⟨?_, ?_, fun _ => ?_, fun h => absurd h hL⟩ <;>
        rcases rs with _ | ⟨r, rs'⟩ <;> split_ifs <;> simp_all

/-! ## Théorème (H) -/

theorem vkOne_spec (A : View) (p q k : ℕ) (hk : (aOut A.a (if p = 0 then 0 else 1)).2 = k)
    (y : List Tok × ℕ × (Bool × List ℕ)) (hy : vkY A p k (fl (A.R.1.headD .A)) = y)
    (W : List (List Tok)) (hW : vkW A p = W)
    (aW : List Tok) (haW : (W.getLast?.getD []).takeWhile isAB = aW)
    (c : ℕ) (hc : (W.getLast?.getD []).length - aW.length = c) :
    vkOne A p q =
      initViews W.dropLast (clR (ctxM aW (heirP c y.2.1))) ++
      [⟨aW, cl (heirP c y.2.1),
        (let rsH : Bool × List ℕ :=
           if c = 0 then y.2.2
           else if y.2.2.1 then (true, [if 2 ≤ c then 0 else cl y.2.1])
           else (false, heirRs c y.2.1 y.2.2.2)
         if rsH.1 then (true, if heirP c y.2.1 = 0 then rsH.2 else []) else chainV (heirP c y.2.1) rsH.2).1,
        (let rsH : Bool × List ℕ :=
           if c = 0 then y.2.2
           else if y.2.2.1 then (true, [if 2 ≤ c then 0 else cl y.2.1])
           else (false, heirRs c y.2.1 y.2.2.2)
         if rsH.1 then (true, if heirP c y.2.1 = 0 then rsH.2 else []) else chainV (heirP c y.2.1) rsH.2).2,
        clR (nextCtx (A.R.1, q))⟩] := by
  subst hk hy hW haW hc; rfl

theorem IcB_spec (p : ℕ) (rs : List ℕ) (h : IcB p rs = true) : Ic p rs := by
  intro hL
  simp only [IcB, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · omega
  · refine ⟨fun i hi1 hi2 => ?_, fun hp => ?_⟩
    · rcases h1 i hi2 with h | h
      · omega
      · exact h
    · rcases h2 with h | h
      · omega
      · exact h

theorem Ic_congr {p p' : ℕ} (h : 1 ≤ p ↔ 1 ≤ p') (rs : List ℕ) (hI : Ic p rs) : Ic p' rs :=
  fun hL => ⟨(hI hL).1, fun hp => (hI hL).2 (h.mpr hp)⟩

theorem piece_mkU (w : List Tok) (hw : pieceOK w = true) :
    w = mkU (w.takeWhile isAB) 0 (List.replicate (w.length - (w.takeWhile isAB).length - 1) 0) ∧
      Ic 0 (List.replicate (w.length - (w.takeWhile isAB).length - 1) 0) := by
  obtain ⟨h1, h2, h3⟩ := pieceOK_spec w hw
  refine ⟨?_, fun hL => by simp at hL; omega⟩
  rw [mkU, chainT_zeros, show w.length - (w.takeWhile isAB).length - 1 + 1 =
    w.length - (w.takeWhile isAB).length by omega]
  simpa using h1

theorem isAB_good (t : Tok) (h : isAB t = true) : Good t := by
  cases t <;> simp_all [isAB, Good]

theorem twoOK_head (two : List Tok) (h : twoOK two = true) :
    two.headD .A = .A ∨ two.headD .A = .B := by
  have h' : two = [.A, .A] ∨ two = [.A, .B] ∨ two = [.A, .C] ∨ two = [.A, .O 1] ∨
      two = [.B, .A] ∨ two = [.B, .B] ∨ two = [.B, .C] ∨ two = [.B, .O 1] := by
    simpa [twoOK] using h
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem split_last (W : List (List Tok)) (h : W ≠ []) :
    W = W.dropLast ++ [W.getLast?.getD []] := by
  rw [List.getLast?_eq_getLast h]
  exact (List.dropLast_append_getLast h).symm

/-- **(H)** : les vues des enfants d'un état sont l'une des issues symboliques de sa vue, et les
enfants restent des états mkU satisfaisant l'invariant des chaînes. -/
theorem H_mkU (a : List Tok) (hab : ∀ t ∈ a, isAB t = true) (p : ℕ) (rs : List ℕ)
    (R : List Tok × ℕ) (hI : Ic p rs) (hchk : chkV (viewOf a p rs R) = true) :
    (children (mkU a p rs, R)).map alpha ∈ vkidsG (viewOf a p rs R) ∧
    ∀ s ∈ children (mkU a p rs, R), ∃ a' p' rs', s.1 = mkU a' p' rs' ∧
      (∀ t ∈ a', isAB t = true) ∧ Ic p' rs' := by
  set A := viewOf a p rs R with hAdef
  have hAa : A.a = a := rfl
  have hAR : A.R = clR R := rfl
  have hchk' := hchk
  simp only [chkV, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk'
  obtain ⟨⟨⟨hhead, -⟩, htwo⟩, hps⟩ := hchk'
  have ha : a.head? = some .A ∨ a.head? = some .B := hhead
  have hg : ∀ t ∈ a, Good t := fun t ht => isAB_good t (hab t ht)
  have htwo' : twoOK R.1 = true := htwo
  have hn := twoOK_head R.1 htwo'
  set pr := repP p with hprdef
  have hpr : pr ∈ vkPs A := repP_mem p A rfl
  set qr := repQ R.1 R.2 with hqrdef
  have hqr : qr ∈ vkQs A := repQ_mem R A rfl
  have hP := hps pr hpr
  set g := (if p = 0 then 0 else 1) with hgdef
  have hgr : (if pr = 0 then 0 else 1) = g := repP_eq_zero p
  obtain ⟨X, k, hX⟩ : ∃ X k, aOut a g = (X, k) := ⟨_, _, rfl⟩
  have hk : k ≤ 1 := by have := aOut_snd_le a g; rw [hX] at this; exact this
  set f := fl (R.1.headD .A) with hfdef
  obtain ⟨pre, m, rs2, hy⟩ : ∃ pre m rs2, ytri k p rs f = (pre, m, rs2) := ⟨_, _, _, rfl⟩
  have hv := vkY_ytri A p rs k f hk hI (viewOf_lg a p rs R) (viewOf_rs a p rs R)
  rw [hy] at hv
  have hk' : (aOut A.a (if pr = 0 then 0 else 1)).2 = k := by rw [hAa, hgr, hX]
  rw [hk'] at hP
  have hWdef : vkW A pr = units (X ++ pre) := by
    unfold vkW; rw [hAa, hgr, hX]; exact congrArg (fun z => units (X ++ z)) hv.1
  set W := vkW A pr with hWset
  set y := vkY A pr k f with hyset
  set last := W.getLast?.getD [] with hlastdef
  set aW := last.takeWhile isAB with haWdef
  set c := last.length - aW.length with hcdef
  have hfA : fl (A.R.1.headD .A) = f := rfl
  rw [hfA] at hP
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq] at hP
  obtain ⟨⟨⟨⟨⟨⟨hWne, hinit⟩, hlast⟩, haWne⟩, hlgc⟩, hm6⟩, hIcB⟩ := hP
  have hWeq : units (X ++ pre) = W.dropLast ++ [aW ++ List.replicate c .C] := by
    rw [← hWdef, ← hlast]; exact split_last W hWne
  have hlgA : A.lg = decide (7 ≤ rs.length) := viewOf_lg a p rs R
  have hcl : cl m = cl y.2.1 := hv.2.1
  have habW : ∀ t ∈ aW, isAB t = true := takeWhile_all last
  have hviews := children_views a ha hg p rs R hn X k hX pre m rs2 hy W.dropLast aW c hWeq hinit
    haWne habW
  -- m = y.2.1 dès que c ≠ 0 (chaîne exacte)
  have hmy : c ≠ 0 → m = y.2.1 := by
    intro hc0
    have hlg0 : A.lg = false := by
      rcases hlgc with h | h
      · exact h
      · exact absurd h hc0
    have h6 : y.2.1 ≤ PP := by
      rcases hm6 with (h | h) | h
      · rw [hlg0] at h; exact absurd h (by simp)
      · exact absurd h hc0
      · exact h
    simp [cl, PP] at hcl h6; omega
  refine ⟨?_, ?_⟩
  · have key : (children (mkU a p rs, R)).map alpha = vkOne A pr qr := by
      rw [hviews, vkOne_spec A pr qr k hk' y rfl W rfl aW rfl c rfl]
      rw [clR_ctxM aW _ _ (cl_heirP c _ _ hcl)]
      congr 2
      simp only [viewOf, View.mk.injEq]
      refine ⟨trivial, cl_heirP c _ _ hcl, ?_⟩
      have hctx : (( nextCtx R).1, cl (nextCtx R).2) = clR (nextCtx (A.R.1, qr)) :=
        nextCtx_rep R.1 htwo' R.2
      by_cases hL : 7 ≤ rs.length
      · have hc0 : c = 0 := by
          rcases hlgc with h | h
          · rw [hlgA] at h; simp at h; omega
          · exact h
        have hy2 : y.2.2 = (true, [PP + 1]) := hv.2.2.2 hL
        obtain ⟨hl1, hl2, -⟩ := ytri_long k p rs f hL hI
        rw [hy] at hl1 hl2
        simp only at hl1 hl2
        have hz : m = 0 ↔ y.2.1 = 0 := cl_eq_zero hcl
        simp only [hc0, heirP, heirRs, if_true, hy2]
        have hcv : chainV m rs2 = (true, if m = 0 then [PP + 1] else []) := by
          unfold chainV
          rw [if_neg (by simp [PP]; omega)]
          by_cases hm0 : m = 0
          · simp [hm0, cl, PP] at hl2 ⊢; omega
          · simp [hm0]
        rw [hcv]
        by_cases hm0 : m = 0
        · have : y.2.1 = 0 := hz.mp hm0
          simp [hm0, this, hctx]
        · have : y.2.1 ≠ 0 := fun h => hm0 (hz.mpr h)
          simp [hm0, this, hctx]
      · have hy2 : y.2.2 = (false, rs2) := hv.2.2.1 (by omega)
        by_cases hc0 : c = 0
        · simp only [hc0, heirP, heirRs, if_true, hy2]
          rw [chainV_congr m y.2.1 (cl_eq_zero hcl)]
          simp [hctx]
        · have hm := hmy hc0
          simp only [hy2, if_neg hc0]
          rw [hm]
          simp [hctx, heirP, hc0]
    rw [key]
    exact List.mem_flatMap.mpr ⟨pr, hpr, List.mem_map.mpr ⟨qr, hqr, rfl⟩⟩
  · rw [children_eq a ha hg p rs R hn X k hX pre m rs2 hy W.dropLast aW c hWeq]
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · have hs1 : s.1 ∈ W.dropLast := (List.of_mem_zip hs).1
      have hpk : pieceOK s.1 = true := by
        simp only [initOK, Bool.and_eq_true, List.all_eq_true] at hinit
        exact hinit.1 _ hs1
      obtain ⟨e, hIc⟩ := piece_mkU s.1 hpk
      exact ⟨_, _, _, e, takeWhile_all s.1, hIc⟩
    · simp only [List.mem_singleton] at hs
      subst hs
      refine ⟨aW, heirP c m, heirRs c m rs2, rfl, habW, ?_⟩
      by_cases hL : 7 ≤ rs.length
      · have hc0 : c = 0 := by
          rcases hlgc with h | h
          · rw [hlgA] at h; simp at h; omega
          · exact h
        obtain ⟨-, -, hl3⟩ := ytri_long k p rs f hL hI
        rw [hy] at hl3
        simpa [hc0, heirP, heirRs] using hl3
      · have hlg0 : A.lg = false := by rw [hlgA]; simp; omega
        have hIc : IcB (heirP c y.2.1) (heirRs c y.2.1 y.2.2.2) = true := by
          rcases hIcB with h | h
          · rw [hlg0] at h; exact absurd h (by simp)
          · exact h
        have hy2 : y.2.2 = (false, rs2) := hv.2.2.1 (by omega)
        rw [hy2] at hIc
        have hIc' := IcB_spec _ _ hIc
        by_cases hc0 : c = 0
        · simp only [hc0, heirP, heirRs, if_true] at hIc' ⊢
          exact Ic_congr (by have := cl_eq_zero hcl; omega) rs2 hIc'
        · rw [hmy hc0]; exact hIc'


end OMA.S_oeis_a289176


-- ===== Size.lean =====

/-!
# OEIS A289176 — bornes de taille des unités (K3)

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

À compiler après `Blocks.lean` et `R2.lean`. Si p, les plages et la longueur de la chaîne sont
≤ B (B ≥ 18) et que la vue passe `chkV` et `szOK`, les enfants vérifient la même borne avec B + 1.
-/

namespace OMA.S_oeis_a289176

/-- Bornes de taille : mot actif ≤ 5 blocs, dernière pièce de l'image ≤ 12 blocs. -/
def szOK (A : View) : Bool :=
  decide (A.a.length ≤ 5) && (vkPs A).all fun p => decide (((vkW A p).getLast?.getD []).length ≤ 12)

theorem ytri_size (k p : ℕ) (rs : List ℕ) (f B : ℕ) (hf : f ≤ 1) (hB : 1 ≤ B)
    (hp : p ≤ B) (hr : ∀ r ∈ rs, r ≤ B) :
    (ytri k p rs f).2.1 ≤ B + 1 ∧ (∀ r ∈ (ytri k p rs f).2.2, r ≤ B + 1) ∧
      (ytri k p rs f).2.2.length ≤ rs.length + 1 := by
  unfold ytri
  split_ifs with h1 h2
  · refine ⟨by dsimp only; omega, ?_, by simp⟩
    intro x hx
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl
    · have := hr y hy; omega
    · omega
  · rcases rs with _ | ⟨r, rs'⟩
    · exact ⟨by dsimp only; omega, by simp, by simp⟩
    · have hr0 := hr r (by simp)
      refine ⟨by dsimp only; omega, ?_, by simp⟩
      intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨y, hy, rfl⟩ | rfl
      · have := hr y (by simp [hy]); omega
      · omega
  · rcases rs with _ | ⟨r, rs'⟩
    · exact ⟨by dsimp only; omega, by simp, by simp⟩
    · have hr0 := hr r (by simp)
      refine ⟨by dsimp only; omega, ?_, by simp⟩
      intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨y, hy, rfl⟩ | rfl
      · have := hr y (by simp [hy]); omega
      · omega

/-- Borne de taille d'un état mkU. -/
def SzB (B p : ℕ) (rs : List ℕ) : Prop := p ≤ B ∧ (∀ r ∈ rs, r ≤ B) ∧ rs.length ≤ B

theorem size_mkU (a : List Tok) (hab : ∀ t ∈ a, isAB t = true) (p : ℕ) (rs : List ℕ)
    (R : List Tok × ℕ) (hI : Ic p rs) (hchk : chkV (viewOf a p rs R) = true)
    (hsz : szOK (viewOf a p rs R) = true) (B : ℕ) (hB : 18 ≤ B) (hS : SzB B p rs) :
    ∀ s ∈ children (mkU a p rs, R), ∃ a' p' rs', s.1 = mkU a' p' rs' ∧ (∀ t ∈ a', isAB t = true) ∧
      SzB (B + 1) p' rs' := by
  set A := viewOf a p rs R with hAdef
  have hAa : A.a = a := rfl
  have hAR : A.R = clR R := rfl
  have hchk' := hchk
  simp only [chkV, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk'
  obtain ⟨⟨⟨hhead, -⟩, htwo⟩, hps⟩ := hchk'
  have ha : a.head? = some .A ∨ a.head? = some .B := hhead
  have hg : ∀ t ∈ a, Good t := fun t ht => isAB_good t (hab t ht)
  have htwo' : twoOK R.1 = true := htwo
  have hn := twoOK_head R.1 htwo'
  set pr := repP p with hprdef
  have hpr : pr ∈ vkPs A := repP_mem p A rfl
  set qr := repQ R.1 R.2 with hqrdef
  have hqr : qr ∈ vkQs A := repQ_mem R A rfl
  have hP := hps pr hpr
  set g := (if p = 0 then 0 else 1) with hgdef
  have hgr : (if pr = 0 then 0 else 1) = g := repP_eq_zero p
  obtain ⟨X, k, hX⟩ : ∃ X k, aOut a g = (X, k) := ⟨_, _, rfl⟩
  have hk : k ≤ 1 := by have := aOut_snd_le a g; rw [hX] at this; exact this
  set f := fl (R.1.headD .A) with hfdef
  obtain ⟨pre, m, rs2, hy⟩ : ∃ pre m rs2, ytri k p rs f = (pre, m, rs2) := ⟨_, _, _, rfl⟩
  have hv := vkY_ytri A p rs k f hk hI (viewOf_lg a p rs R) (viewOf_rs a p rs R)
  rw [hy] at hv
  have hk' : (aOut A.a (if pr = 0 then 0 else 1)).2 = k := by rw [hAa, hgr, hX]
  rw [hk'] at hP
  have hWdef : vkW A pr = units (X ++ pre) := by
    unfold vkW; rw [hAa, hgr, hX]; exact congrArg (fun z => units (X ++ z)) hv.1
  set W := vkW A pr with hWset
  set y := vkY A pr k f with hyset
  set last := W.getLast?.getD [] with hlastdef
  set aW := last.takeWhile isAB with haWdef
  set c := last.length - aW.length with hcdef
  have hfA : fl (A.R.1.headD .A) = f := rfl
  rw [hfA] at hP
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq] at hP
  obtain ⟨⟨⟨⟨⟨⟨hWne, hinit⟩, hlast⟩, haWne⟩, hlgc⟩, hm6⟩, hIcB⟩ := hP
  have hWeq : units (X ++ pre) = W.dropLast ++ [aW ++ List.replicate c .C] := by
    rw [← hWdef, ← hlast]; exact split_last W hWne
  have hlgA : A.lg = decide (7 ≤ rs.length) := viewOf_lg a p rs R
  have hszl : last.length ≤ 12 := by
    simp only [szOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsz
    exact hsz.2 pr hpr
  obtain ⟨hpB, hrB, hlB⟩ := hS
  have hf1 : f ≤ 1 := fl_le _ (by rcases hn with h | h <;> rw [h] <;> trivial)
  have hyS := ytri_size k p rs f B hf1 (by omega) hpB hrB
  rw [hy] at hyS
  simp only at hyS
  obtain ⟨hmB, hr2B, hl2⟩ := hyS
  rw [children_eq a ha hg p rs R hn X k hX pre m rs2 hy W.dropLast aW c hWeq]
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · have hs1 : s.1 ∈ W.dropLast := (List.of_mem_zip hs).1
    have hpk : pieceOK s.1 = true := by
      simp only [initOK, Bool.and_eq_true, List.all_eq_true] at hinit
      exact hinit.1 _ hs1
    obtain ⟨e, -⟩ := piece_mkU s.1 hpk
    obtain ⟨-, -, h7⟩ := pieceOK_spec s.1 hpk
    refine ⟨_, _, _, e, takeWhile_all s.1, by omega, ?_, ?_⟩
    · intro r hr; simp only [List.mem_replicate] at hr; omega
    · simp only [List.length_replicate]; omega
  · simp only [List.mem_singleton] at hs
    subst hs
    refine ⟨aW, heirP c m, heirRs c m rs2, rfl, takeWhile_all last, ?_, ?_, ?_⟩
    · unfold heirP; split_ifs <;> omega
    · intro r hr
      unfold heirRs at hr
      split_ifs at hr
      · exact hr2B r hr
      · simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hr
        rcases hr with h | rfl | h
        · omega
        · omega
        · exact hr2B r h
    · unfold heirRs
      split_ifs with hc0
      · omega
      · have hlg0 : rs.length < 7 := by
          rcases hlgc with h | h
          · rw [hlgA] at h; simpa using h
          · exact absurd h hc0
        have hcl : c ≤ 12 := by omega
        simp only [List.length_append, List.length_replicate, List.length_cons]
        omega

end OMA.S_oeis_a289176


-- ===== ViewsData.lean =====

namespace OMA.S_oeis_a289176

/-- Les vues de la clôture (générées par `scripts/closure_gen.py`). -/
def allV : List View := [
  ⟨[.A], 7, true, [], ([.A, .B], 0)⟩,
  ⟨[.A], 7, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.A], 7, true, [], ([.B, .A], 0)⟩,
  ⟨[.A], 7, true, [], ([.B, .B], 0)⟩,
  ⟨[.A], 7, true, [], ([.B, .C], 0)⟩,
  ⟨[.A], 7, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.A], 7, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.A], 7, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.A], 7, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.A], 7, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.A], 7, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.A], 7, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.A], 0, false, [], ([.B, .C], 0)⟩,
  ⟨[.A], 0, false, [], ([.B, .O 1], 1)⟩,
  ⟨[.A], 0, false, [], ([.B, .O 1], 2)⟩,
  ⟨[.A], 0, false, [], ([.B, .O 1], 3)⟩,
  ⟨[.A], 0, false, [], ([.B, .O 1], 4)⟩,
  ⟨[.A], 2, false, [], ([.B, .A], 0)⟩,
  ⟨[.A], 2, false, [2], ([.B, .A], 0)⟩,
  ⟨[.A], 3, false, [1], ([.B, .B], 0)⟩,
  ⟨[.A], 3, false, [2], ([.A, .B], 0)⟩,
  ⟨[.A], 3, false, [2], ([.A, .O 1], 0)⟩,
  ⟨[.A], 3, false, [2], ([.B, .A], 0)⟩,
  ⟨[.A], 5, false, [5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.A], 6, false, [4, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.A], 6, false, [5, 3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.A], 6, false, [5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.A, .O 1], 0)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.B, .A], 0)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.B, .B], 0)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.B, .C], 0)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.B, .O 1], 7)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.B, .O 1], 1)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.B, .O 1], 2)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.B, .O 1], 3)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.B, .O 1], 4)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.B, .O 1], 5)⟩,
  ⟨[.A], 6, false, [5, 4, 3, 2], ([.B, .O 1], 6)⟩,
  ⟨[.A, .B, .A], 2, false, [2], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .A], 3, false, [1], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.A, .O 1], 0)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.B, .C], 0)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.B, .O 1], 7)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.B, .O 1], 1)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.B, .O 1], 2)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.B, .O 1], 3)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.B, .O 1], 4)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.B, .O 1], 5)⟩,
  ⟨[.A, .B, .A], 3, false, [2], ([.B, .O 1], 6)⟩,
  ⟨[.A, .B, .A], 4, false, [4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .A], 5, false, [3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .A], 5, false, [4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .A, .B, .A], 1, false, [], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .A, .B, .A], 2, false, [], ([.A, .O 1], 0)⟩,
  ⟨[.A, .B, .A, .B, .A], 2, false, [], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.B, .C], 0)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.A, .B, .B], 7, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.A, .B, .B], 0, false, [1], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .B], 0, false, [2], ([.A, .O 1], 0)⟩,
  ⟨[.A, .B, .B], 0, false, [2], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .B], 0, false, [2], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .B], 0, false, [2], ([.B, .C], 0)⟩,
  ⟨[.A, .B, .B], 0, false, [5, 3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .B], 0, true, [7], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .B], 1, false, [6, 4, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.B, .C], 0)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.A, .B, .B], 1, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.B, .C], 0)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.A, .B, .B], 2, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.B, .C], 0)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.A, .B, .B], 3, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.B, .C], 0)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.A, .B, .B], 4, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.B, .C], 0)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.A, .B, .B], 5, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.B, .B], 0)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.B, .C], 0)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.A, .B, .B], 6, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.A, .B, .B, .A], 0, false, [2], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .B, .A], 1, false, [2, 2], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .B, .A], 2, false, [4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.A, .B, .B, .B], 1, false, [], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .B, .B], 2, false, [3, 2], ([.A, .B], 0)⟩,
  ⟨[.A, .B, .B, .B], 4, false, [4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B], 7, true, [], ([.A, .B], 0)⟩,
  ⟨[.B], 7, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B], 7, true, [], ([.B, .A], 0)⟩,
  ⟨[.B], 7, true, [], ([.B, .B], 0)⟩,
  ⟨[.B], 7, true, [], ([.B, .C], 0)⟩,
  ⟨[.B], 7, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B], 7, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B], 7, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B], 7, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B], 7, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B], 7, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B], 7, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B], 0, false, [], ([.B, .B], 0)⟩,
  ⟨[.B], 0, false, [1], ([.B, .B], 0)⟩,
  ⟨[.B], 0, false, [4, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B], 0, false, [5, 3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B], 0, false, [5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.A, .O 1], 0)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.B, .A], 0)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.B, .B], 0)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.B, .C], 0)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.B, .O 1], 7)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.B, .O 1], 1)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.B, .O 1], 2)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.B, .O 1], 3)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.B, .O 1], 4)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.B, .O 1], 5)⟩,
  ⟨[.B], 0, false, [5, 4, 3, 2], ([.B, .O 1], 6)⟩,
  ⟨[.B], 0, true, [7], ([.A, .B], 0)⟩,
  ⟨[.B], 0, true, [7], ([.A, .O 1], 0)⟩,
  ⟨[.B], 0, true, [7], ([.B, .A], 0)⟩,
  ⟨[.B], 0, true, [7], ([.B, .B], 0)⟩,
  ⟨[.B], 0, true, [7], ([.B, .C], 0)⟩,
  ⟨[.B], 0, true, [7], ([.B, .O 1], 7)⟩,
  ⟨[.B], 0, true, [7], ([.B, .O 1], 1)⟩,
  ⟨[.B], 0, true, [7], ([.B, .O 1], 2)⟩,
  ⟨[.B], 0, true, [7], ([.B, .O 1], 3)⟩,
  ⟨[.B], 0, true, [7], ([.B, .O 1], 4)⟩,
  ⟨[.B], 0, true, [7], ([.B, .O 1], 5)⟩,
  ⟨[.B], 0, true, [7], ([.B, .O 1], 6)⟩,
  ⟨[.B], 1, false, [], ([.A, .B], 0)⟩,
  ⟨[.B], 1, false, [], ([.A, .O 1], 0)⟩,
  ⟨[.B], 1, false, [], ([.B, .A], 0)⟩,
  ⟨[.B], 1, false, [], ([.B, .B], 0)⟩,
  ⟨[.B], 1, false, [], ([.B, .C], 0)⟩,
  ⟨[.B], 1, false, [], ([.B, .O 1], 7)⟩,
  ⟨[.B], 1, false, [], ([.B, .O 1], 1)⟩,
  ⟨[.B], 1, false, [], ([.B, .O 1], 2)⟩,
  ⟨[.B], 1, false, [], ([.B, .O 1], 3)⟩,
  ⟨[.B], 1, false, [], ([.B, .O 1], 4)⟩,
  ⟨[.B], 1, false, [], ([.B, .O 1], 5)⟩,
  ⟨[.B], 1, false, [], ([.B, .O 1], 6)⟩,
  ⟨[.B], 1, false, [4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B], 1, false, [7, 6, 4, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B], 1, true, [], ([.A, .B], 0)⟩,
  ⟨[.B], 1, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B], 1, true, [], ([.B, .A], 0)⟩,
  ⟨[.B], 1, true, [], ([.B, .B], 0)⟩,
  ⟨[.B], 1, true, [], ([.B, .C], 0)⟩,
  ⟨[.B], 1, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B], 1, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B], 1, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B], 1, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B], 1, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B], 1, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B], 1, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B], 2, false, [3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B], 2, false, [4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B], 2, false, [4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.A, .O 1], 0)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.B, .A], 0)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.B, .B], 0)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.B, .C], 0)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.B, .O 1], 7)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.B, .O 1], 1)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.B, .O 1], 2)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.B, .O 1], 3)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.B, .O 1], 4)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.B, .O 1], 5)⟩,
  ⟨[.B], 2, false, [4, 3, 2], ([.B, .O 1], 6)⟩,
  ⟨[.B], 2, false, [6, 6, 5, 3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B], 2, false, [7, 5, 5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B], 2, true, [], ([.A, .B], 0)⟩,
  ⟨[.B], 2, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B], 2, true, [], ([.B, .A], 0)⟩,
  ⟨[.B], 2, true, [], ([.B, .B], 0)⟩,
  ⟨[.B], 2, true, [], ([.B, .C], 0)⟩,
  ⟨[.B], 2, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B], 2, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B], 2, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B], 2, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B], 2, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B], 2, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B], 2, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B], 3, false, [6, 5, 3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B], 3, true, [], ([.A, .B], 0)⟩,
  ⟨[.B], 3, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B], 3, true, [], ([.B, .A], 0)⟩,
  ⟨[.B], 3, true, [], ([.B, .B], 0)⟩,
  ⟨[.B], 3, true, [], ([.B, .C], 0)⟩,
  ⟨[.B], 3, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B], 3, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B], 3, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B], 3, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B], 3, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B], 3, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B], 3, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B], 4, false, [5, 5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B], 4, false, [6, 4, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B], 4, true, [], ([.A, .B], 0)⟩,
  ⟨[.B], 4, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B], 4, true, [], ([.B, .A], 0)⟩,
  ⟨[.B], 4, true, [], ([.B, .B], 0)⟩,
  ⟨[.B], 4, true, [], ([.B, .C], 0)⟩,
  ⟨[.B], 4, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B], 4, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B], 4, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B], 4, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B], 4, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B], 4, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B], 4, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B], 5, true, [], ([.A, .B], 0)⟩,
  ⟨[.B], 5, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B], 5, true, [], ([.B, .A], 0)⟩,
  ⟨[.B], 5, true, [], ([.B, .B], 0)⟩,
  ⟨[.B], 5, true, [], ([.B, .C], 0)⟩,
  ⟨[.B], 5, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B], 5, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B], 5, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B], 5, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B], 5, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B], 5, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B], 5, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B], 6, true, [], ([.A, .B], 0)⟩,
  ⟨[.B], 6, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B], 6, true, [], ([.B, .A], 0)⟩,
  ⟨[.B], 6, true, [], ([.B, .B], 0)⟩,
  ⟨[.B], 6, true, [], ([.B, .C], 0)⟩,
  ⟨[.B], 6, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B], 6, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B], 6, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B], 6, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B], 6, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B], 6, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B], 6, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B, .A], 7, true, [], ([.A, .B], 0)⟩,
  ⟨[.B, .A], 7, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B, .A], 7, true, [], ([.B, .A], 0)⟩,
  ⟨[.B, .A], 7, true, [], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 7, true, [], ([.B, .C], 0)⟩,
  ⟨[.B, .A], 7, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B, .A], 7, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B, .A], 7, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B, .A], 7, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B, .A], 7, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B, .A], 7, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B, .A], 7, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B, .A], 0, false, [1], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 0, false, [2], ([.A, .B], 0)⟩,
  ⟨[.B, .A], 0, false, [2], ([.A, .O 1], 0)⟩,
  ⟨[.B, .A], 0, false, [2], ([.B, .A], 0)⟩,
  ⟨[.B, .A], 0, false, [2], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 0, false, [2], ([.B, .C], 0)⟩,
  ⟨[.B, .A], 0, false, [2], ([.B, .O 1], 7)⟩,
  ⟨[.B, .A], 0, false, [2], ([.B, .O 1], 1)⟩,
  ⟨[.B, .A], 0, false, [2], ([.B, .O 1], 2)⟩,
  ⟨[.B, .A], 0, false, [2], ([.B, .O 1], 3)⟩,
  ⟨[.B, .A], 0, false, [2], ([.B, .O 1], 4)⟩,
  ⟨[.B, .A], 0, false, [2], ([.B, .O 1], 5)⟩,
  ⟨[.B, .A], 0, false, [2], ([.B, .O 1], 6)⟩,
  ⟨[.B, .A], 0, false, [3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .A], 0, false, [4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .A], 0, false, [4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 1, false, [4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 2, false, [], ([.A, .O 1], 0)⟩,
  ⟨[.B, .A], 2, false, [], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 2, false, [], ([.B, .C], 0)⟩,
  ⟨[.B, .A], 2, false, [], ([.B, .O 1], 1)⟩,
  ⟨[.B, .A], 2, false, [], ([.B, .O 1], 2)⟩,
  ⟨[.B, .A], 2, false, [7, 6, 4, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 3, false, [5, 3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .A], 3, false, [6, 6, 5, 3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .A], 3, false, [7, 5, 5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 4, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.A, .O 1], 0)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.B, .C], 0)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.B, .O 1], 7)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.B, .O 1], 1)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.B, .O 1], 2)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.B, .O 1], 3)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.B, .O 1], 4)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.B, .O 1], 5)⟩,
  ⟨[.B, .A], 3, false, [7, 6, 5, 4, 3, 2], ([.B, .O 1], 6)⟩,
  ⟨[.B, .A], 4, true, [], ([.A, .B], 0)⟩,
  ⟨[.B, .A], 4, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B, .A], 4, true, [], ([.B, .A], 0)⟩,
  ⟨[.B, .A], 4, true, [], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 4, true, [], ([.B, .C], 0)⟩,
  ⟨[.B, .A], 4, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B, .A], 4, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B, .A], 4, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B, .A], 4, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B, .A], 4, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B, .A], 4, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B, .A], 4, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B, .A], 5, false, [6, 6, 5, 3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .A], 5, true, [], ([.A, .B], 0)⟩,
  ⟨[.B, .A], 5, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B, .A], 5, true, [], ([.B, .A], 0)⟩,
  ⟨[.B, .A], 5, true, [], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 5, true, [], ([.B, .C], 0)⟩,
  ⟨[.B, .A], 5, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B, .A], 5, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B, .A], 5, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B, .A], 5, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B, .A], 5, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B, .A], 5, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B, .A], 5, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B, .A], 6, true, [], ([.A, .B], 0)⟩,
  ⟨[.B, .A], 6, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B, .A], 6, true, [], ([.B, .A], 0)⟩,
  ⟨[.B, .A], 6, true, [], ([.B, .B], 0)⟩,
  ⟨[.B, .A], 6, true, [], ([.B, .C], 0)⟩,
  ⟨[.B, .A], 6, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B, .A], 6, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B, .A], 6, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B, .A], 6, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B, .A], 6, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B, .A], 6, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B, .A], 6, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B, .A, .A], 0, false, [], ([.A, .C], 0)⟩,
  ⟨[.B, .A, .A], 0, false, [], ([.B, .C], 0)⟩,
  ⟨[.B, .A, .A], 0, false, [], ([.B, .O 1], 1)⟩,
  ⟨[.B, .A, .B], 1, false, [], ([.B, .A], 0)⟩,
  ⟨[.B, .A, .B], 2, false, [1], ([.B, .B], 0)⟩,
  ⟨[.B, .A, .B], 3, false, [3, 1], ([.B, .B], 0)⟩,
  ⟨[.B, .B], 7, false, [7, 5, 5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .B], 7, true, [], ([.A, .B], 0)⟩,
  ⟨[.B, .B], 7, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B, .B], 7, true, [], ([.B, .A], 0)⟩,
  ⟨[.B, .B], 7, true, [], ([.B, .B], 0)⟩,
  ⟨[.B, .B], 7, true, [], ([.B, .C], 0)⟩,
  ⟨[.B, .B], 7, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B, .B], 7, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B, .B], 7, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B, .B], 7, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B, .B], 7, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B, .B], 7, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B, .B], 7, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B, .B], 0, false, [], ([.B, .B], 0)⟩,
  ⟨[.B, .B], 0, false, [2], ([.A, .B], 0)⟩,
  ⟨[.B, .B], 0, false, [3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .B], 1, false, [], ([.A, .B], 0)⟩,
  ⟨[.B, .B], 1, false, [], ([.A, .O 1], 0)⟩,
  ⟨[.B, .B], 1, false, [], ([.B, .A], 0)⟩,
  ⟨[.B, .B], 1, false, [], ([.B, .B], 0)⟩,
  ⟨[.B, .B], 1, false, [], ([.B, .C], 0)⟩,
  ⟨[.B, .B], 1, false, [], ([.B, .O 1], 7)⟩,
  ⟨[.B, .B], 1, false, [], ([.B, .O 1], 1)⟩,
  ⟨[.B, .B], 1, false, [], ([.B, .O 1], 2)⟩,
  ⟨[.B, .B], 1, false, [], ([.B, .O 1], 3)⟩,
  ⟨[.B, .B], 1, false, [], ([.B, .O 1], 4)⟩,
  ⟨[.B, .B], 1, false, [], ([.B, .O 1], 5)⟩,
  ⟨[.B, .B], 1, false, [], ([.B, .O 1], 6)⟩,
  ⟨[.B, .B], 1, false, [2, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .B], 1, false, [3, 1], ([.B, .B], 0)⟩,
  ⟨[.B, .B], 1, false, [3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .B], 3, false, [6, 5, 3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .B], 4, false, [4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .B], 4, false, [5, 5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .B], 4, false, [6, 4, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 3, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.A, .O 1], 0)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.B, .B], 0)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.B, .C], 0)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.B, .O 1], 7)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.B, .O 1], 1)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.B, .O 1], 2)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.B, .O 1], 3)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.B, .O 1], 4)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.B, .O 1], 5)⟩,
  ⟨[.B, .B], 4, false, [6, 5, 4, 3, 2], ([.B, .O 1], 6)⟩,
  ⟨[.B, .B], 5, true, [], ([.A, .B], 0)⟩,
  ⟨[.B, .B], 5, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B, .B], 5, true, [], ([.B, .A], 0)⟩,
  ⟨[.B, .B], 5, true, [], ([.B, .B], 0)⟩,
  ⟨[.B, .B], 5, true, [], ([.B, .C], 0)⟩,
  ⟨[.B, .B], 5, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B, .B], 5, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B, .B], 5, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B, .B], 5, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B, .B], 5, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B, .B], 5, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B, .B], 5, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B, .B], 6, false, [5, 5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .B], 6, true, [], ([.A, .B], 0)⟩,
  ⟨[.B, .B], 6, true, [], ([.A, .O 1], 0)⟩,
  ⟨[.B, .B], 6, true, [], ([.B, .A], 0)⟩,
  ⟨[.B, .B], 6, true, [], ([.B, .B], 0)⟩,
  ⟨[.B, .B], 6, true, [], ([.B, .C], 0)⟩,
  ⟨[.B, .B], 6, true, [], ([.B, .O 1], 7)⟩,
  ⟨[.B, .B], 6, true, [], ([.B, .O 1], 1)⟩,
  ⟨[.B, .B], 6, true, [], ([.B, .O 1], 2)⟩,
  ⟨[.B, .B], 6, true, [], ([.B, .O 1], 3)⟩,
  ⟨[.B, .B], 6, true, [], ([.B, .O 1], 4)⟩,
  ⟨[.B, .B], 6, true, [], ([.B, .O 1], 5)⟩,
  ⟨[.B, .B], 6, true, [], ([.B, .O 1], 6)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.A, .B], 0)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.A, .O 1], 0)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.B, .A], 0)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.B, .B], 0)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.B, .C], 0)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.B, .O 1], 7)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.B, .O 1], 1)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.B, .O 1], 2)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.B, .O 1], 3)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.B, .O 1], 4)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.B, .O 1], 5)⟩,
  ⟨[.B, .B, .A], 0, false, [], ([.B, .O 1], 6)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [0], ([.A, .B], 0)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [1, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.A, .B], 0)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.A, .O 1], 0)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.B, .B], 0)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.B, .C], 0)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.B, .O 1], 7)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.B, .O 1], 1)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.B, .O 1], 2)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.B, .O 1], 3)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.B, .O 1], 4)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.B, .O 1], 5)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [2, 3, 2], ([.B, .O 1], 6)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [3, 5, 4, 2, 2], ([.B, .A], 0)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [4, 4, 4, 3, 1], ([.B, .B], 0)⟩,
  ⟨[.B, .B, .A, .A], 0, false, [4, 5, 3, 3, 2], ([.A, .B], 0)⟩]

/-- Indice de la vue de s₀ = (BBAACC, AB). -/
def i0 : ℕ := 490

/-- Issues de chaque vue, en indices dans `allV`. -/
def optIdx : List (List (List ℕ)) := [
  [[407], [456], [469]],
  [[407], [456], [469]],
  [[404], [453], [466]],
  [[406], [455], [468]],
  [[405], [454], [467]],
  [[409], [414], [415], [458], [463], [464], [471], [476], [477]],
  [[407], [456], [469]],
  [[408], [457], [470]],
  [[410], [459], [472]],
  [[411], [460], [473]],
  [[412], [461], [474]],
  [[413], [462], [475]],
  [[335]],
  [[336]],
  [[337]],
  [[338]],
  [[339]],
  [[417]],
  [[418]],
  [[431]],
  [[432]],
  [[432]],
  [[433]],
  [[434]],
  [[436]],
  [[437]],
  [[438]],
  [[439]],
  [[440]],
  [[440]],
  [[441]],
  [[443]],
  [[442]],
  [[446], [451], [452]],
  [[444]],
  [[445]],
  [[447]],
  [[448]],
  [[449]],
  [[450]],
  [[491]],
  [[492]],
  [[493]],
  [[493]],
  [[494]],
  [[496]],
  [[495]],
  [[499], [504], [505]],
  [[497]],
  [[498]],
  [[500]],
  [[501]],
  [[502]],
  [[503]],
  [[506]],
  [[507]],
  [[508]],
  [[490, 155]],
  [[490, 72]],
  [[490, 74]],
  [[483, 161], [488, 285], [489, 297]],
  [[483, 161], [488, 285], [489, 297]],
  [[483, 158], [488, 282], [489, 294]],
  [[483, 160], [488, 284], [489, 296]],
  [[483, 159], [488, 283], [489, 295]],
  [[483, 163], [483, 168], [483, 169], [488, 287], [488, 292], [488, 293], [489, 299], [489, 304], [489, 305]],
  [[483, 161], [488, 285], [489, 297]],
  [[483, 162], [488, 286], [489, 298]],
  [[483, 164], [488, 288], [489, 300]],
  [[483, 165], [488, 289], [489, 301]],
  [[483, 166], [488, 290], [489, 302]],
  [[483, 167], [488, 291], [489, 303]],
  [[479, 18]],
  [[479, 19]],
  [[479, 20]],
  [[479, 22]],
  [[479, 21]],
  [[479, 24]],
  [[479, 0]],
  [[481, 465]],
  [[481, 407]],
  [[481, 407]],
  [[481, 404]],
  [[481, 406]],
  [[481, 405]],
  [[481, 409], [481, 414], [481, 415]],
  [[481, 407]],
  [[481, 408]],
  [[481, 410]],
  [[481, 411]],
  [[481, 412]],
  [[481, 413]],
  [[482, 191]],
  [[482, 191]],
  [[482, 188]],
  [[482, 190]],
  [[482, 189]],
  [[482, 193], [482, 198], [482, 199]],
  [[482, 191]],
  [[482, 192]],
  [[482, 194]],
  [[482, 195]],
  [[482, 196]],
  [[482, 197]],
  [[484, 217]],
  [[484, 217]],
  [[484, 214]],
  [[484, 216]],
  [[484, 215]],
  [[484, 219], [484, 224], [484, 225]],
  [[484, 217]],
  [[484, 218]],
  [[484, 220]],
  [[484, 221]],
  [[484, 222]],
  [[484, 223]],
  [[485, 246]],
  [[485, 246]],
  [[485, 243]],
  [[485, 245]],
  [[485, 244]],
  [[485, 248], [485, 253], [485, 254]],
  [[485, 246]],
  [[485, 247]],
  [[485, 249]],
  [[485, 250]],
  [[485, 251]],
  [[485, 252]],
  [[486, 259]],
  [[486, 259]],
  [[486, 256]],
  [[486, 258]],
  [[486, 257]],
  [[486, 261], [486, 266], [486, 267]],
  [[486, 259]],
  [[486, 260]],
  [[486, 262]],
  [[486, 263]],
  [[486, 264]],
  [[486, 265]],
  [[487, 273]],
  [[487, 273]],
  [[487, 270]],
  [[487, 272]],
  [[487, 271]],
  [[487, 275], [487, 280], [487, 281]],
  [[487, 273]],
  [[487, 274]],
  [[487, 276]],
  [[487, 277]],
  [[487, 278]],
  [[487, 279]],
  [[478, 41]],
  [[478, 156]],
  [[478, 77]],
  [[480, 318]],
  [[480, 334]],
  [[480, 341]],
  [[161], [285], [297]],
  [[161], [285], [297]],
  [[158], [282], [294]],
  [[160], [284], [296]],
  [[159], [283], [295]],
  [[163], [168], [169], [287], [292], [293], [299], [304], [305]],
  [[161], [285], [297]],
  [[162], [286], [298]],
  [[164], [288], [300]],
  [[165], [289], [301]],
  [[166], [290], [302]],
  [[167], [291], [303]],
  [[17]],
  [[18]],
  [[23]],
  [[24]],
  [[25]],
  [[26]],
  [[27]],
  [[27]],
  [[28]],
  [[30]],
  [[29]],
  [[33], [38], [39]],
  [[31]],
  [[32]],
  [[34]],
  [[35]],
  [[36]],
  [[37]],
  [[3]],
  [[3]],
  [[0]],
  [[2]],
  [[1]],
  [[5], [10], [11]],
  [[3]],
  [[4]],
  [[6]],
  [[7]],
  [[8]],
  [[9]],
  [[416]],
  [[416]],
  [[419]],
  [[421]],
  [[420]],
  [[424], [429], [430]],
  [[422]],
  [[423]],
  [[425]],
  [[426]],
  [[427]],
  [[428]],
  [[435]],
  [[403]],
  [[407]],
  [[407]],
  [[404]],
  [[406]],
  [[405]],
  [[409], [414], [415]],
  [[407]],
  [[408]],
  [[410]],
  [[411]],
  [[412]],
  [[413]],
  [[172]],
  [[173]],
  [[174]],
  [[175]],
  [[175]],
  [[176]],
  [[178]],
  [[177]],
  [[181], [186], [187]],
  [[179]],
  [[180]],
  [[182]],
  [[183]],
  [[184]],
  [[185]],
  [[191]],
  [[188]],
  [[191]],
  [[191]],
  [[188]],
  [[190]],
  [[189]],
  [[193], [198], [199]],
  [[191]],
  [[192]],
  [[194]],
  [[195]],
  [[196]],
  [[197]],
  [[213]],
  [[217]],
  [[217]],
  [[214]],
  [[216]],
  [[215]],
  [[219], [224], [225]],
  [[217]],
  [[218]],
  [[220]],
  [[221]],
  [[222]],
  [[223]],
  [[241]],
  [[242]],
  [[246]],
  [[246]],
  [[243]],
  [[245]],
  [[244]],
  [[248], [253], [254]],
  [[246]],
  [[247]],
  [[249]],
  [[250]],
  [[251]],
  [[252]],
  [[259]],
  [[259]],
  [[256]],
  [[258]],
  [[257]],
  [[261], [266], [267]],
  [[259]],
  [[260]],
  [[262]],
  [[263]],
  [[264]],
  [[265]],
  [[273]],
  [[273]],
  [[270]],
  [[272]],
  [[271]],
  [[275], [280], [281]],
  [[273]],
  [[274]],
  [[276]],
  [[277]],
  [[278]],
  [[279]],
  [[63], [131], [143]],
  [[63], [131], [143]],
  [[60], [128], [140]],
  [[62], [130], [142]],
  [[61], [129], [141]],
  [[65], [70], [71], [133], [138], [139], [145], [150], [151]],
  [[63], [131], [143]],
  [[64], [132], [144]],
  [[66], [134], [146]],
  [[67], [135], [147]],
  [[68], [136], [148]],
  [[69], [137], [149]],
  [[40]],
  [[41]],
  [[41]],
  [[42]],
  [[44]],
  [[43]],
  [[47], [52], [53]],
  [[45]],
  [[46]],
  [[48]],
  [[49]],
  [[50]],
  [[51]],
  [[54]],
  [[55]],
  [[56]],
  [[157]],
  [[72]],
  [[74]],
  [[73]],
  [[75]],
  [[76]],
  [[78]],
  [[79]],
  [[83]],
  [[80]],
  [[82]],
  [[83]],
  [[80]],
  [[82]],
  [[83]],
  [[83]],
  [[80]],
  [[82]],
  [[81]],
  [[85], [90], [91]],
  [[83]],
  [[84]],
  [[86]],
  [[87]],
  [[88]],
  [[89]],
  [[95]],
  [[95]],
  [[92]],
  [[94]],
  [[93]],
  [[97], [102], [103]],
  [[95]],
  [[96]],
  [[98]],
  [[99]],
  [[100]],
  [[101]],
  [[107]],
  [[107]],
  [[107]],
  [[104]],
  [[106]],
  [[105]],
  [[109], [114], [115]],
  [[107]],
  [[108]],
  [[110]],
  [[111]],
  [[112]],
  [[113]],
  [[119]],
  [[119]],
  [[116]],
  [[118]],
  [[117]],
  [[121], [126], [127]],
  [[119]],
  [[120]],
  [[122]],
  [[123]],
  [[124]],
  [[125]],
  [[57]],
  [[58]],
  [[59]],
  [[152]],
  [[153]],
  [[154]],
  [[306], [385]],
  [[309], [388]],
  [[309], [388]],
  [[306], [385]],
  [[308], [387]],
  [[307], [386]],
  [[311], [316], [317], [390], [395], [396]],
  [[309], [388]],
  [[310], [389]],
  [[312], [391]],
  [[313], [392]],
  [[314], [393]],
  [[315], [394]],
  [[400]],
  [[401]],
  [[402]],
  [[318]],
  [[318]],
  [[319]],
  [[321]],
  [[320]],
  [[324], [329], [330]],
  [[322]],
  [[323]],
  [[325]],
  [[326]],
  [[327]],
  [[328]],
  [[331]],
  [[332]],
  [[333]],
  [[340]],
  [[341]],
  [[342]],
  [[343]],
  [[344]],
  [[345]],
  [[346]],
  [[347]],
  [[347]],
  [[348]],
  [[350]],
  [[349]],
  [[353], [358], [359]],
  [[351]],
  [[352]],
  [[354]],
  [[355]],
  [[356]],
  [[357]],
  [[363]],
  [[363]],
  [[360]],
  [[362]],
  [[361]],
  [[365], [370], [371]],
  [[363]],
  [[364]],
  [[366]],
  [[367]],
  [[368]],
  [[369]],
  [[372]],
  [[376]],
  [[376]],
  [[373]],
  [[375]],
  [[374]],
  [[378], [383], [384]],
  [[376]],
  [[377]],
  [[379]],
  [[380]],
  [[381]],
  [[382]],
  [[398, 170]],
  [[398, 170]],
  [[399, 200]],
  [[399, 202]],
  [[399, 201]],
  [[399, 205], [399, 210], [399, 211]],
  [[399, 203]],
  [[399, 204]],
  [[399, 206]],
  [[399, 207]],
  [[399, 208]],
  [[399, 209]],
  [[397, 12, 171]],
  [[397, 13, 212]],
  [[397, 14, 226]],
  [[397, 14, 227]],
  [[397, 14, 228]],
  [[397, 14, 228]],
  [[397, 14, 229]],
  [[397, 14, 231]],
  [[397, 14, 230]],
  [[397, 14, 234], [397, 14, 239], [397, 14, 240]],
  [[397, 14, 232]],
  [[397, 14, 233]],
  [[397, 14, 235]],
  [[397, 14, 236]],
  [[397, 14, 237]],
  [[397, 14, 238]],
  [[397, 15, 255]],
  [[397, 16, 268]],
  [[397, 16, 269]]]

/-- Poids du certificat de croissance taboue (θ = 139/100). -/
def wts : List ℕ := [
  10813248, 10813248, 10813248, 10813248, 10813248, 10813248, 10813248, 10813248, 10813248, 10813248, 10813248, 10813248,
  16357224, 14411271, 14540736, 14411271, 14411271, 17472552, 15391045, 10512649, 10164957, 10164957, 10164957, 11541486,
  11084828, 11084828, 11084828, 11084828, 11084828, 11084828, 11084828, 11084828, 11084828, 11084828, 11084828, 11084828,
  11084828, 11084828, 11084828, 11084828, 23879306, 22098421, 21976091, 21976091, 21976091, 21976091, 21976091, 21976091,
  21976091, 21976091, 21976091, 21976091, 21976091, 21976091, 22225251, 21291483, 21291483, 22435371, 21346541, 18641667,
  19466242, 19466242, 19466242, 19466242, 19466242, 19466242, 19466242, 19466242, 19466242, 19466242, 19466242, 19466242,
  28281692, 24772055, 24521917, 24521917, 24521917, 25183694, 24988313, 24241166, 23761904, 23761904, 23761904, 23761904,
  23761904, 23761904, 23761904, 23761904, 23761904, 23761904, 23761904, 23761904, 23032545, 23032545, 23032545, 23032545,
  23032545, 23032545, 23032545, 23032545, 23032545, 23032545, 23032545, 23032545, 21662375, 21662375, 21662375, 21662375,
  21662375, 21662375, 21662375, 21662375, 21662375, 21662375, 21662375, 21662375, 20201454, 20201454, 20201454, 20201454,
  20201454, 20201454, 20201454, 20201454, 20201454, 20201454, 20201454, 20201454, 20375262, 20375262, 20375262, 20375262,
  20375262, 20375262, 20375262, 20375262, 20375262, 20375262, 20375262, 20375262, 19100900, 19100900, 19100900, 19100900,
  19100900, 19100900, 19100900, 19100900, 19100900, 19100900, 19100900, 19100900, 33107142, 40916897, 35326763, 29795165,
  32953980, 29982453, 5894924, 5894924, 5894924, 5894924, 5894924, 5894924, 5894924, 5894924, 5894924, 5894924,
  5894924, 5894924, 13570181, 12072694, 9303227, 8974696, 8974696, 8974696, 8974696, 8974696, 8974696, 8974696,
  8974696, 8974696, 8974696, 8974696, 8974696, 8974696, 8974696, 8974696, 8779315, 8779315, 8779315, 8779315,
  8779315, 8779315, 8779315, 8779315, 8779315, 8779315, 8779315, 8779315, 14564561, 14564561, 11128543, 10465424,
  11128543, 10419874, 10419874, 10465424, 10419874, 10419874, 10419874, 10419874, 11263283, 9823799, 9823799, 9823799,
  9823799, 9823799, 9823799, 9823799, 9823799, 9823799, 9823799, 9823799, 9823799, 9823799, 7692969, 7456616,
  7456616, 7456616, 7456616, 7456616, 7456616, 7456616, 7456616, 7456616, 7456616, 7456616, 7456616, 7456616,
  7456616, 7316054, 7316054, 7316054, 7316054, 7316054, 7316054, 7316054, 7316054, 7316054, 7316054, 7316054,
  7316054, 7316054, 7316054, 8067482, 8067482, 8067482, 8067482, 8067482, 8067482, 8067482, 8067482, 8067482,
  8067482, 8067482, 8067482, 8067482, 6263349, 6263349, 6263349, 6263349, 6263349, 6263349, 6263349, 6263349,
  6263349, 6263349, 6263349, 6263349, 6263349, 6263349, 6803944, 6803944, 6803944, 6803944, 6803944, 6803944,
  6803944, 6803944, 6803944, 6803944, 6803944, 6803944, 5506006, 5506006, 5506006, 5506006, 5506006, 5506006,
  5506006, 5506006, 5506006, 5506006, 5506006, 5506006, 15658462, 15658462, 15658462, 15658462, 15658462, 15658462,
  15658462, 15658462, 15658462, 15658462, 15658462, 15658462, 18179357, 16898145, 16898145, 16810138, 16810138, 16810138,
  16810138, 16810138, 16810138, 16810138, 16810138, 16810138, 16810138, 16989389, 16317614, 16317614, 22570110, 21346541,
  18641667, 18821622, 18641667, 18641667, 18977204, 18439688, 18094895, 18094895, 18094895, 18094895, 18094895, 18094895,
  18094895, 18094895, 18094895, 18094895, 18094895, 18094895, 18094895, 18094895, 18094895, 18094895, 18094895, 18094895,
  17570176, 17570176, 17570176, 17570176, 17570176, 17570176, 17570176, 17570176, 17570176, 17570176, 17570176, 17570176,
  16584443, 16584443, 16584443, 16584443, 16584443, 16584443, 16584443, 16584443, 16584443, 16584443, 16584443, 16584443,
  16584443, 15533420, 15533420, 15533420, 15533420, 15533420, 15533420, 15533420, 15533420, 15533420, 15533420, 15533420,
  15533420, 17140555, 16357224, 14411271, 24818088, 30436617, 26414938, 12265081, 12265081, 12265081, 12265081, 12265081,
  12265081, 12265081, 12265081, 12265081, 12265081, 12265081, 12265081, 12265081, 18854740, 22896847, 20003552, 14078674,
  14078674, 13156939, 13093624, 13156939, 13093624, 13093624, 13093624, 13093624, 13093624, 13093624, 13093624, 13222582,
  12739291, 12739291, 14652665, 14265963, 14017911, 14017911, 14017911, 14017911, 14017911, 14017911, 14017911, 14017911,
  14017911, 14017911, 14017911, 14017911, 14017911, 14017911, 14017911, 14017911, 14017911, 13640415, 13640415, 13640415,
  13640415, 13640415, 13640415, 13640415, 13640415, 13640415, 13640415, 13640415, 13640415, 12931254, 12931254, 12931254,
  12931254, 12931254, 12931254, 12931254, 12931254, 12931254, 12931254, 12931254, 12931254, 12931254, 22530507, 22530507,
  21845922, 19373967, 21845922, 18864133, 18896903, 19373967, 18864133, 18896903, 18864133, 18864133, 33784512, 31802236,
  29326805, 29156767, 29156767, 29156767, 29156767, 29156767, 29156767, 29156767, 29156767, 29156767, 29156767, 29156767,
  29156767, 29156767, 29503098, 28205161, 28205161]

end OMA.S_oeis_a289176


-- ===== Checks.lean =====

/-!
# OEIS A289176 — contrôles finis sur les 509 vues (`decide +kernel`)

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

À compiler après `Blocks.lean`, `R2.lean` et `ViewsData.lean`.
-/

namespace OMA.S_oeis_a289176

theorem closureG : ∀ A ∈ allV, ∀ o ∈ vkidsG A, ∀ c ∈ o, c ∈ allV := by decide +kernel

theorem chkV_all : ∀ A ∈ allV, chkV A = true := by decide +kernel

theorem vkidsG_eq_F : ∀ A ∈ allV, vkidsG A = vkidsF A := by decide +kernel

end OMA.S_oeis_a289176


-- ===== CertDefs.lean =====

/-!
# OEIS A289176 — définitions des certificats finis sur les vues

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

À compiler après `Blocks.lean`, `R2.lean`, `ViewsData.lean`. Les contrôles `decide +kernel` sont
dans `Certs.lean`.
-/

namespace OMA.S_oeis_a289176

def vidx (v : View) : ℕ := allV.idxOf v

/-- Vue de s₀ = (BBAACC, AB). -/
def vs0 : View := ⟨[.B, .B, .A, .A], 0, false, [0], ([.A, .B], 0)⟩

def minL : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x :: y :: t => min x (minL (y :: t))

/-- Itération minorante de G(7/10), mise à l'échelle par 10ⁿ. -/
def stepH (n : ℕ) (H : List ℕ) : List ℕ :=
  optIdx.map fun os => minL (os.map fun o =>
    (o.map fun j => if j = i0 then 7 * 10 ^ n else 7 * H.getD j 0).sum)

def Hs : ℕ → List ℕ
  | 0 => List.replicate allV.length 0
  | n + 1 => stepH n (Hs n)

/-- Minorant du nombre de premiers retours en s₀ à la profondeur exacte n + 1. -/
def stepC (first : Bool) (C : List ℕ) : List ℕ :=
  optIdx.map fun os => minL (os.map fun o =>
    (o.map fun j => if first then (if j = i0 then 1 else 0)
      else (if j = i0 then 0 else C.getD j 0)).sum)

def Cs : ℕ → List ℕ
  | 0 => stepC true []
  | n + 1 => stepC false (Cs n)


end OMA.S_oeis_a289176


-- ===== Tree.lean =====

/-!
# Arbres de substitution : décomposition par dernier ancêtre, équation de renouvellement

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Cadre général : un type d'états S, une substitution `ch : S → Multiset S` (enfants), un état
de référence s₀. Génération k : A k = gen^k L. Opérateur tabou τ M = (enfants de M) privés de s₀.

Résultat : A k = N k • {s₀} + Σ_{i<k} N i • τ^(k−i) {s₀} + τ^k (L privé de s₀), d'où
l'équation de renouvellement N (k+1) = Σ_{i ≤ k} N i · g (k+1−i) + b (k+1) et, pour tout poids
additif W, W(A k) = Σ_{i ≤ k} N i · W(τ^(k−i) {s₀}) + W(τ^k (L privé de s₀)).
-/

namespace Tree

open Multiset Finset

variable {S : Type*} [DecidableEq S] (ch : S → Multiset S) (s₀ : S)

/-- Génération suivante. -/
def gen (M : Multiset S) : Multiset S := M.bind ch

/-- Opérateur tabou : enfants privés de s₀. -/
def tau (M : Multiset S) : Multiset S := (gen ch M).filter (· ≠ s₀)

/-- Génération k issue de L. -/
def A (L : Multiset S) (k : ℕ) : Multiset S := (gen ch)^[k] L

/-- Nombre d'occurrences de s₀ à la génération k. -/
def N (L : Multiset S) (k : ℕ) : ℕ := (A ch L k).count s₀

theorem gen_add (M M' : Multiset S) : gen ch (M + M') = gen ch M + gen ch M' := by
  simp [gen]

theorem gen_nsmul (n : ℕ) (M : Multiset S) : gen ch (n • M) = n • gen ch M := by
  induction n with
  | zero => simp [gen]
  | succ n ih => rw [succ_nsmul, gen_add, ih, succ_nsmul]

theorem tau_add (M M' : Multiset S) : tau ch s₀ (M + M') = tau ch s₀ M + tau ch s₀ M' := by
  simp [tau, gen_add]

theorem tau_nsmul (n : ℕ) (M : Multiset S) : tau ch s₀ (n • M) = n • tau ch s₀ M := by
  induction n with
  | zero => simp [tau, gen]
  | succ n ih => rw [succ_nsmul, tau_add, ih, succ_nsmul]

theorem tau_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset S) :
    tau ch s₀ (∑ i ∈ s, f i) = ∑ i ∈ s, tau ch s₀ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tau, gen]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, tau_add, ih]

theorem filter_eq_self_nsmul (M : Multiset S) :
    M.filter (· = s₀) = M.count s₀ • {s₀} := by
  rw [Multiset.filter_eq' M s₀, Multiset.nsmul_singleton]

/-- Toute multiset se découpe en sa partie s₀ et le reste. -/
theorem split_s0 (M : Multiset S) :
    M = M.count s₀ • {s₀} + M.filter (· ≠ s₀) := by
  rw [← filter_eq_self_nsmul]
  exact (Multiset.filter_add_not (· = s₀) M).symm

theorem A_succ (L : Multiset S) (k : ℕ) : A ch L (k + 1) = gen ch (A ch L k) := by
  simp [A, Function.iterate_succ_apply']

theorem gen_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset S) :
    gen ch (∑ i ∈ s, f i) = ∑ i ∈ s, gen ch (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gen]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gen_add, ih]

/-- **Décomposition par dernier ancêtre s₀.** -/
theorem decomp (L : Multiset S) : ∀ k,
    A ch L k = N ch s₀ L k • {s₀} +
      (∑ i ∈ Finset.range k, N ch s₀ L i • (tau ch s₀)^[k - i] {s₀}) +
      (tau ch s₀)^[k] (L.filter (· ≠ s₀))
  | 0 => by
    simp only [A, Function.iterate_zero, id, N, Finset.range_zero, Finset.sum_empty, add_zero]
    exact split_s0 s₀ L
  | k + 1 => by
    have ih := decomp L k
    have h1 : A ch L (k + 1) = N ch s₀ L (k + 1) • {s₀} + tau ch s₀ (A ch L k) := by
      unfold N tau
      rw [A_succ]
      exact split_s0 s₀ _
    rw [h1, ih, tau_add, tau_add, tau_nsmul, tau_sum, Finset.sum_range_succ]
    have e1 : (tau ch s₀)^[k + 1] (L.filter (· ≠ s₀)) =
        tau ch s₀ ((tau ch s₀)^[k] (L.filter (· ≠ s₀))) := by
      rw [Function.iterate_succ_apply']
    have e2 : ∀ i ∈ Finset.range k, tau ch s₀ (N ch s₀ L i • (tau ch s₀)^[k - i] {s₀}) =
        N ch s₀ L i • (tau ch s₀)^[k + 1 - i] {s₀} := by
      intro i hi
      have hik := Finset.mem_range.mp hi
      rw [tau_nsmul]
      have : k + 1 - i = (k - i) + 1 := by omega
      rw [this, Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl e2, e1]
    have e3 : (tau ch s₀)^[k + 1 - k] {s₀} = tau ch s₀ {s₀} := by
      rw [show k + 1 - k = 1 by omega]; rfl
    rw [e3]
    abel

/-- Noyau de premiers retours : g n = nombre de s₀ parmi les enfants de τ^(n−1) {s₀}. -/
def g (n : ℕ) : ℕ := if n = 0 then 0 else (gen ch ((tau ch s₀)^[n - 1] {s₀})).count s₀

/-- Terme de bord. -/
def b (L : Multiset S) (n : ℕ) : ℕ :=
  if n = 0 then L.count s₀ else (gen ch ((tau ch s₀)^[n - 1] (L.filter (· ≠ s₀)))).count s₀

theorem g_succ (j : ℕ) : g ch s₀ (j + 1) = (gen ch ((tau ch s₀)^[j] {s₀})).count s₀ := by
  simp [g]

theorem count_gen_sum_nsmul (s : Finset ℕ) (c : ℕ → ℕ) (M : ℕ → Multiset S) :
    (gen ch (∑ i ∈ s, c i • M i)).count s₀ = ∑ i ∈ s, c i * (gen ch (M i)).count s₀ := by
  rw [gen_sum, Multiset.count_sum']
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [gen_nsmul, Multiset.count_nsmul]

/-- **Équation de renouvellement** (forme exacte de `Renewal.Hyp.eq`, avec g 0 = 0). -/
theorem renewal_eq (L : Multiset S) (n : ℕ) :
    N ch s₀ L n = b ch s₀ L n + ∑ j ∈ Finset.range (n + 1), g ch s₀ j * N ch s₀ L (n - j) := by
  rcases n with _ | k
  · simp [N, A, b, g]
  · have hN : N ch s₀ L (k + 1) = (gen ch (A ch L k)).count s₀ := by
      simp only [N, A_succ]
    have hb : b ch s₀ L (k + 1) = (gen ch ((tau ch s₀)^[k] (L.filter (· ≠ s₀)))).count s₀ := by
      simp [b]
    have hswap : ∑ j ∈ Finset.range (k + 1 + 1), g ch s₀ j * N ch s₀ L (k + 1 - j) =
        ∑ i ∈ Finset.range (k + 1 + 1), g ch s₀ (k + 1 - i) * N ch s₀ L i := by
      rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => g ch s₀ a * N ch s₀ L c),
        ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => g ch s₀ c * N ch s₀ L a)]
      have := Finset.Nat.sum_antidiagonal_swap (n := k + 1)
        (f := fun ij : ℕ × ℕ => g ch s₀ ij.2 * N ch s₀ L ij.1)
      simpa using this
    have hsum : ∑ i ∈ Finset.range k, N ch s₀ L i * (gen ch ((tau ch s₀)^[k - i] {s₀})).count s₀ =
        ∑ i ∈ Finset.range k, g ch s₀ (k + 1 - i) * N ch s₀ L i := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hik := Finset.mem_range.mp hi
      rw [show k + 1 - i = (k - i) + 1 by omega, g_succ, mul_comm]
    have hz : g ch s₀ (k + 1 - (k + 1)) = 0 := by simp [g]
    have h1 : g ch s₀ (k + 1 - k) = (gen ch {s₀}).count s₀ := by
      rw [show k + 1 - k = 0 + 1 by omega, g_succ]; rfl
    rw [hswap, Finset.sum_range_succ, Finset.sum_range_succ, hz, h1, hb, hN, decomp ch s₀ L k,
      gen_add, gen_add, Multiset.count_add, Multiset.count_add, gen_nsmul, Multiset.count_nsmul,
      count_gen_sum_nsmul, hsum]
    ring

/-- **Poids additifs** (nombre de lettres, de zéros…) : décomposition de W(A k). -/
theorem weight_decomp (W : Multiset S →+ ℕ) (L : Multiset S) (k : ℕ) :
    W (A ch L k) = N ch s₀ L k * W {s₀} +
      ∑ i ∈ Finset.range k, N ch s₀ L i * W ((tau ch s₀)^[k - i] {s₀}) +
      W ((tau ch s₀)^[k] (L.filter (· ≠ s₀))) := by
  rw [decomp ch s₀ L k, _root_.map_add, _root_.map_add, _root_.map_nsmul, _root_.map_sum, smul_eq_mul]
  congr 2
  exact Finset.sum_congr rfl (fun i _ => by rw [_root_.map_nsmul, smul_eq_mul])

/-- Poids réel d'une multiset. -/
noncomputable def wt (V : S → ℝ) (M : Multiset S) : ℝ := (M.map V).sum

theorem wt_add (V : S → ℝ) (M M' : Multiset S) : wt V (M + M') = wt V M + wt V M' := by
  simp [wt]

/-- Le poids de τ M est la somme des poids des τ {s}, s ∈ M. -/
theorem wt_tau (V : S → ℝ) (M : Multiset S) :
    wt V (tau ch s₀ M) = (M.map (fun s => wt V (tau ch s₀ {s}))).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [wt, tau, gen]
  | cons a M ih =>
    rw [← Multiset.singleton_add, tau_add, wt_add, ih, Multiset.map_add, Multiset.sum_add,
      Multiset.map_singleton, Multiset.sum_singleton]

/-- **Certificat de croissance** : si chaque état vérifie wt(τ{s}) ≤ θ V(s) (V ≥ 0),
alors wt(τ^n M) ≤ θ^n wt(M). -/
theorem tau_iter_bound (V : S → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hcert : ∀ s, wt V (tau ch s₀ {s}) ≤ θ * V s) (M : Multiset S) :
    ∀ n, wt V ((tau ch s₀)^[n] M) ≤ θ ^ n * wt V M
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', wt_tau, pow_succ]
    have h1 : ((((tau ch s₀)^[n] M).map (fun s => wt V (tau ch s₀ {s})))).sum ≤
        ((((tau ch s₀)^[n] M).map (fun s => θ * V s))).sum :=
      Multiset.sum_map_le_sum_map _ _ (fun s _ => hcert s)
    have h2 : ((((tau ch s₀)^[n] M).map (fun s => θ * V s))).sum = θ * wt V ((tau ch s₀)^[n] M) := by
      rw [wt, Multiset.sum_map_mul_left]
    have h3 := tau_iter_bound V θ hθ hcert M n
    calc _ ≤ _ := h1
      _ = θ * wt V ((tau ch s₀)^[n] M) := h2
      _ ≤ θ * (θ ^ n * wt V M) := mul_le_mul_of_nonneg_left h3 hθ
      _ = θ ^ n * θ * wt V M := by ring

end Tree


-- ===== Sound.lean =====

/-!
# OEIS A289176 — des vues à l'arbre concret : bons états, arbre tronqué, s₀

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

À compiler après `Blocks.lean`, `R2.lean`, `ViewsData.lean`, `CertDefs.lean`. Les résultats des
contrôles finis (`Checks.lean`, `Certs.lean`) entrent ici comme hypothèses explicites.
-/

namespace OMA.S_oeis_a289176

/-- Bon état : unité de la forme mkU a p rs (lue sur l'état), invariant des chaînes, vue dans
la clôture. -/
def goodB (s : State) : Bool :=
  s.1 == mkU (s.1.takeWhile isAB) ((runsAux (s.1.dropWhile isAB) 0 []).headD 0)
      (runsAux (s.1.dropWhile isAB) 0 []).tail.dropLast &&
    IcB ((runsAux (s.1.dropWhile isAB) 0 []).headD 0) (runsAux (s.1.dropWhile isAB) 0 []).tail.dropLast &&
    allV.contains (alpha s)

theorem good_spec (s : State) (h : goodB s = true) :
    ∃ a p rs, s.1 = mkU a p rs ∧ (∀ t ∈ a, isAB t = true) ∧ Ic p rs ∧ alpha s ∈ allV := by
  simp only [goodB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨_, _, _, h.1.1, takeWhile_all _, IcB_spec _ _ h.1.2, by simpa using h.2⟩

theorem IcB_of_Ic (p : ℕ) (rs : List ℕ) (hI : Ic p rs) : IcB p rs = true := by
  simp only [IcB, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  by_cases hL : rs.length < 7
  · exact Or.inl hL
  · right
    obtain ⟨h1, h2⟩ := hI (by omega)
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases hi0 : i = 0
      · exact Or.inl hi0
      · exact Or.inr (h1 i (by omega) hi)
    · by_cases hp : p = 0
      · exact Or.inl hp
      · exact Or.inr (h2 (by omega))

theorem good_of (a : List Tok) (hab : ∀ t ∈ a, isAB t = true) (p : ℕ) (rs : List ℕ)
    (R : List Tok × ℕ) (hI : Ic p rs) (hv : alpha (mkU a p rs, R) ∈ allV) :
    goodB (mkU a p rs, R) = true := by
  obtain ⟨h1, h2⟩ := takeWhile_mkU a hab p rs
  have hr : runsAux (List.replicate p (.O 1) ++ chainT (rs ++ [0])) 0 [] = p :: rs ++ [0] := by
    rw [runsAux_rep, runsAux_chain]; simp
  simp only [goodB, h1, h2, hr]
  simp [IcB_of_Ic p rs hI, hv]

/-- Les enfants d'un bon état sont bons, et leurs vues forment une issue de `vkidsG`. -/
theorem good_children (hchk : ∀ A ∈ allV, chkV A = true)
    (hclos : ∀ A ∈ allV, ∀ o ∈ vkidsG A, ∀ c ∈ o, c ∈ allV) (s : State) (hs : goodB s = true) :
    alpha s ∈ allV ∧ (children s).map alpha ∈ vkidsG (alpha s) ∧
      ∀ c ∈ children s, goodB c = true := by
  obtain ⟨a, p, rs, h1, hab, hI, hv⟩ := good_spec s hs
  obtain ⟨u, R⟩ := s
  simp only at h1
  subst h1
  have hA : alpha (mkU a p rs, R) = viewOf a p rs R := alpha_mkU a hab p rs R
  rw [hA] at hv ⊢
  obtain ⟨hm, hc⟩ := H_mkU a hab p rs R hI (hchk _ hv)
  refine ⟨hv, hm, fun c hcm => ?_⟩
  obtain ⟨a', p', rs', e, hab', hI'⟩ := hc c hcm
  have hcv : alpha c ∈ allV := hclos _ hv _ hm _ (List.mem_map_of_mem hcm)
  obtain ⟨u', R'⟩ := c
  simp only at e
  subst e
  exact good_of a' hab' p' rs' R' hI' hcv

/-- L'état s₀ = (BBAACC, AB). -/
def s0st : State := ([.B, .B, .A, .A, .C, .C], ([.A, .B], 0))

/-- Le deuxième état de x (le même que `s1` de `Link.lean`). -/
def st1 : State := ([.B, .O 1, .C], ([.B, .B], 0))

theorem alpha_s0 : alpha s0st = vs0 := by decide

theorem good_eq_s0 (s : State) (hs : goodB s = true) (h : alpha s = vs0) : s = s0st := by
  obtain ⟨a, p, rs, h1, hab, hI, hv⟩ := good_spec s hs
  obtain ⟨u, R⟩ := s
  simp only at h1
  subst h1
  rw [alpha_mkU a hab p rs R] at h
  by_cases hL : rs.length + 1 ≤ PP + 1
  · have hc : chainV p rs = (false, rs) := by simp [chainV, hL]
    simp only [viewOf, hc, vs0, View.mk.injEq] at h
    obtain ⟨ha, hp, -, hrs, hR⟩ := h
    have hp0 : p = 0 := by simp [cl, PP] at hp; omega
    obtain ⟨R1, R2⟩ := R
    simp only [Prod.mk.injEq] at hR
    have hR2 : R2 = 0 := by have := hR.2; simp [cl, PP] at this; omega
    subst ha hp0 hrs hR2
    rw [hR.1]; rfl
  · have hc : (chainV p rs).1 = true := by simp [chainV, hL]
    simp only [viewOf, vs0, View.mk.injEq] at h
    rw [hc] at h
    simp at h

/-- **Arbre tronqué** : la racine `none` porte A C et a pour enfants elle-même et st1 ; un bon
état a ses `children`, un mauvais état n'en a pas. -/
def chG : Option State → List (Option State)
  | none => [none, some st1]
  | some s => if goodB s then (children s).map some else []

/-! ## Hypothèses finies (prouvées par `decide +kernel` dans `Checks.lean` et `Certs.lean`) -/

structure CertHyp : Prop where
  chk : ∀ A ∈ allV, chkV A = true
  clos : ∀ A ∈ allV, ∀ o ∈ vkidsG A, ∀ c ∈ o, c ∈ allV
  opt : ∀ A ∈ allV, ∀ o ∈ vkidsG A, o.map vidx ∈ optIdx.getD (vidx A) []
  k2 : ∀ i < allV.length, ∀ o ∈ optIdx.getD i [],
    100 * ((o.filter (· ≠ i0)).map (fun j => wts.getD j 0)).sum ≤ 139 * wts.getD i 0
  wpos : ∀ i < allV.length, 1 ≤ wts.getD i 0
  len3 : ∀ i < allV.length, ∀ o ∈ optIdx.getD i [], o.length ≤ 3
  vs0i : vidx vs0 = i0
  i0lt : i0 < allV.length
  good1 : goodB st1 = true
  good0 : goodB s0st = true
  optlen : optIdx.length = allV.length
  k4 : 10 ^ 24 ≤ (Hs 24).getD i0 0
  ga : 0 < (Cs 8).getD i0 0 ∧ 0 < (Cs 9).getD i0 0
  k5 : 0 < (Cs 6).getD (vidx (alpha st1)) 0
  sz : ∀ A ∈ allV, szOK A = true
  ne : ∀ i < allV.length, ∀ o ∈ optIdx.getD i [], o ≠ []

theorem vidx_lt {v : View} (hv : v ∈ allV) : vidx v < allV.length := List.idxOf_lt_length_of_mem hv

theorem vidx_inj {v w : View} (hv : v ∈ allV) (hw : w ∈ allV) (h : vidx v = vidx w) : v = w := by
  simp only [vidx] at h
  exact (List.idxOf_inj hv).mp h

theorem vs0_mem (H : CertHyp) : vs0 ∈ allV := by
  have := H.i0lt; rw [← H.vs0i] at this
  exact List.idxOf_lt_length_iff.mp this

/-- Pour un bon état c : c = s₀ ⇔ indice de sa vue = i0. -/
theorem eq_s0_iff (H : CertHyp) (c : State) (hc : goodB c = true) :
    c = s0st ↔ vidx (alpha c) = i0 := by
  obtain ⟨_, _, _, _, _, _, hv⟩ := good_spec c hc
  constructor
  · rintro rfl; rw [alpha_s0, H.vs0i]
  · intro h
    rw [← H.vs0i] at h
    exact good_eq_s0 c hc (vidx_inj hv (vs0_mem H) h)

def goodO : Option State → Bool
  | none => true
  | some s => goodB s

theorem chG_good (H : CertHyp) (x : Option State) (hx : goodO x = true) :
    ∀ y ∈ chG x, goodO y = true := by
  intro y hy
  cases x with
  | none =>
    simp only [chG, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · rfl
    · exact H.good1
  | some s =>
    simp only [goodO] at hx
    simp only [chG, hx, if_true, List.mem_map] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact (good_children H.chk H.clos s hx).2.2 c hc

/-- Indices des vues des enfants d'un bon état : une issue certifiée. -/
theorem kids_idx (H : CertHyp) (s : State) (hs : goodB s = true) :
    alpha s ∈ allV ∧ ((children s).map (fun c => vidx (alpha c))) ∈ optIdx.getD (vidx (alpha s)) [] := by
  obtain ⟨hv, hm, -⟩ := good_children H.chk H.clos s hs
  have := H.opt _ hv _ hm
  rw [List.map_map] at this
  exact ⟨hv, this⟩

theorem chG_len (H : CertHyp) (x : Option State) : (chG x).length ≤ 3 := by
  cases x with
  | none => simp [chG]
  | some s =>
    simp only [chG]
    split_ifs with hs
    · obtain ⟨hv, hk⟩ := kids_idx H s hs
      have := H.len3 _ (vidx_lt hv) _ hk
      simpa using this
    · simp

/-! ## Arbre tronqué en multiensembles, poids de croissance (K2) -/

/-- Enfants en multiensemble. -/
def chM (x : Option State) : Multiset (Option State) := (chG x : Multiset (Option State))

def s0o : Option State := some s0st

/-- Poids du certificat de croissance (réel). -/
noncomputable def Vw : Option State → ℝ
  | none => 3 * (wts.getD (vidx (alpha st1)) 0 : ℝ)
  | some s => if goodB s then (wts.getD (vidx (alpha s)) 0 : ℝ) else 1

theorem sum_filter_congr {α β : Type*} (l : List α) (p : α → Bool) (q : β → Bool) (f : α → β)
    (w : α → ℝ) (u : β → ℝ) (hpq : ∀ a ∈ l, p a = q (f a)) (hw : ∀ a ∈ l, w a = u (f a)) :
    ((l.filter p).map w).sum = (((l.map f).filter q).map u).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun b hb => hpq b (by simp [hb])) (fun b hb => hw b (by simp [hb]))
    simp only [List.filter_cons, List.map_cons, hpq a (by simp)]
    split_ifs <;> simp [ih', hw a (by simp)]

theorem tau_single (x : Option State) :
    Tree.tau chM s0o {x} = ((chG x).filter (fun y => decide (y ≠ s0o)) : Multiset (Option State)) := by
  simp [Tree.tau, Tree.gen, chM, Multiset.filter_coe]

theorem wt_coe (l : List (Option State)) (V : Option State → ℝ) :
    Tree.wt V (l : Multiset (Option State)) = (l.map V).sum := by
  simp [Tree.wt]

theorem k2_cert (H : CertHyp) (x : Option State) :
    Tree.wt Vw (Tree.tau chM s0o {x}) ≤ (139 / 100 : ℝ) * Vw x := by
  rw [tau_single, wt_coe]
  cases x with
  | none =>
    have hf : ([none, some st1].filter (fun y => decide (y ≠ s0o))) = [none, some st1] := by
      decide
    simp only [chG]
    rw [hf]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have e1 : Vw (some st1) = (wts.getD (vidx (alpha st1)) 0 : ℝ) := by
      simp only [Vw, H.good1, if_true]
    have e0 : Vw none = 3 * (wts.getD (vidx (alpha st1)) 0 : ℝ) := rfl
    rw [e1, e0]
    have : (0 : ℝ) ≤ (wts.getD (vidx (alpha st1)) 0 : ℝ) := by positivity
    linarith
  | some s =>
    simp only [chG]
    by_cases hs : goodB s = true
    · rw [if_pos hs, List.filter_map]
      obtain ⟨hv, hk⟩ := kids_idx H s hs
      have hgood := (good_children H.chk H.clos s hs).2.2
      have e := sum_filter_congr (children s) ((fun y => decide (y ≠ s0o)) ∘ some)
        (fun j => decide (j ≠ i0)) (fun c => vidx (alpha c)) (Vw ∘ some)
        (fun j => (wts.getD j 0 : ℝ))
        (fun c hc => by
          have := eq_s0_iff H c (hgood c hc)
          simp only [Function.comp, s0o, ne_eq, Option.some.injEq]
          by_cases h1 : c = s0st
          · simp [h1, alpha_s0, H.vs0i]
          · have h2 : vidx (alpha c) ≠ i0 := fun h => h1 (this.mpr h)
            simp [h1, h2])
        (fun c hc => by simp [Vw, hgood c hc])
      rw [List.map_map, e]
      have hk2 := H.k2 _ (vidx_lt hv) _ hk
      have hcast : ((((children s).map (fun c => vidx (alpha c))).filter (fun j => decide (j ≠ i0))).map
          (fun j => (wts.getD j 0 : ℝ))).sum =
          ((((((children s).map (fun c => vidx (alpha c))).filter (fun j => decide (j ≠ i0))).map
            (fun j => wts.getD j 0)).sum : ℕ) : ℝ) := by
        rw [Nat.cast_list_sum, List.map_map]; rfl
      rw [hcast]
      simp only [Vw, hs, if_true]
      have : (100 : ℝ) * ((((((children s).map (fun c => vidx (alpha c))).filter
          (fun j => decide (j ≠ i0))).map (fun j => wts.getD j 0)).sum : ℕ) : ℝ) ≤
          139 * (wts.getD (vidx (alpha s)) 0 : ℝ) := by exact_mod_cast hk2
      linarith
    · rw [if_neg hs]
      simp only [List.filter_nil, List.map_nil, List.sum_nil, Vw, hs]
      norm_num


/-! ## Cardinaux (K2 sous la forme de `Glue`) -/

theorem getD_le_sum : ∀ (l : List ℕ) (i : ℕ), l.getD i 0 ≤ l.sum
  | [], i => by simp
  | a :: l, 0 => by simp
  | a :: l, i + 1 => by
    have := getD_le_sum l i
    simp only [List.getD_cons_succ, List.sum_cons]; omega

def Vbig : ℝ := 3 * (wts.sum : ℝ) + 1

theorem W1_ge (H : CertHyp) : 1 ≤ (wts.getD (vidx (alpha st1)) 0 : ℝ) := by
  obtain ⟨_, _, _, _, _, _, hv⟩ := good_spec st1 H.good1
  exact_mod_cast H.wpos _ (vidx_lt hv)

theorem Vw_ge_one (H : CertHyp) (x : Option State) : 1 ≤ Vw x := by
  cases x with
  | none => have := W1_ge H; simp only [Vw]; linarith
  | some s =>
    simp only [Vw]
    split_ifs with hs
    · obtain ⟨_, _, _, _, _, _, hv⟩ := good_spec s hs
      exact_mod_cast H.wpos _ (vidx_lt hv)
    · exact le_rfl

theorem Vw_le (x : Option State) : Vw x ≤ Vbig := by
  have h0 : (0 : ℝ) ≤ wts.sum := by positivity
  cases x with
  | none =>
    simp only [Vw, Vbig]
    have : (wts.getD (vidx (alpha st1)) 0 : ℝ) ≤ wts.sum := by exact_mod_cast getD_le_sum _ _
    linarith
  | some s =>
    simp only [Vw, Vbig]
    split_ifs
    · have : (wts.getD (vidx (alpha s)) 0 : ℝ) ≤ wts.sum := by exact_mod_cast getD_le_sum _ _
      linarith
    · linarith

theorem card_le_wt (H : CertHyp) (M : Multiset (Option State)) :
    (Multiset.card M : ℝ) ≤ Tree.wt Vw M := by
  induction M using Multiset.induction_on with
  | empty => simp [Tree.wt]
  | cons a M ih =>
    have := Vw_ge_one H a
    simp only [Tree.wt, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    push_cast; linarith

theorem wt_le_card (M : Multiset (Option State)) :
    Tree.wt Vw M ≤ Vbig * (Multiset.card M : ℝ) := by
  induction M using Multiset.induction_on with
  | empty => simp [Tree.wt]
  | cons a M ih =>
    have := Vw_le a
    simp only [Tree.wt, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    push_cast; linarith

theorem k2_bound (H : CertHyp) (M : Multiset (Option State)) (hM : Multiset.card M ≤ 1) (n : ℕ) :
    (Multiset.card ((Tree.tau chM s0o)^[n] M) : ℝ) ≤ Vbig * (139 / 100 : ℝ) ^ n := by
  have h1 := card_le_wt H ((Tree.tau chM s0o)^[n] M)
  have h2 := Tree.tau_iter_bound chM s0o Vw (139 / 100) (by norm_num) (k2_cert H) M n
  have h3 := wt_le_card M
  have h4 : (Multiset.card M : ℝ) ≤ 1 := by exact_mod_cast hM
  have hV : 0 ≤ Vbig := le_trans zero_le_one (le_trans (Vw_ge_one H none) (Vw_le none))
  have hp : (0 : ℝ) ≤ (139 / 100 : ℝ) ^ n := by positivity
  calc (Multiset.card ((Tree.tau chM s0o)^[n] M) : ℝ) ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ (139 / 100 : ℝ) ^ n * (Vbig * (Multiset.card M : ℝ)) := mul_le_mul_of_nonneg_left h3 hp
    _ ≤ (139 / 100 : ℝ) ^ n * (Vbig * 1) := by gcongr
    _ = Vbig * (139 / 100 : ℝ) ^ n := by ring

/-! ## Premiers retours en s₀ (K4, g(a) > 0, K5) -/

def cntT (n : ℕ) (x : Option State) : ℕ :=
  (Tree.gen chM ((Tree.tau chM s0o)^[n] {x})).count s0o

theorem tauIter_zero : ∀ n, (Tree.tau chM s0o)^[n] 0 = 0
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    have : Tree.tau chM s0o 0 = 0 := by simp [Tree.tau, Tree.gen]
    rw [this, tauIter_zero n]

theorem tauIter_add : ∀ (n : ℕ) (M M' : Multiset (Option State)),
    (Tree.tau chM s0o)^[n] (M + M') = (Tree.tau chM s0o)^[n] M + (Tree.tau chM s0o)^[n] M'
  | 0, _, _ => rfl
  | n + 1, M, M' => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Tree.tau_add, tauIter_add n]

theorem cnt_list (n : ℕ) : ∀ l : List (Option State),
    (Tree.gen chM ((Tree.tau chM s0o)^[n] (l : Multiset (Option State)))).count s0o =
      (l.map (cntT n)).sum
  | [] => by simp [tauIter_zero, Tree.gen]
  | a :: l => by
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, tauIter_add, Tree.gen_add,
      Multiset.count_add, cnt_list n l]
    simp [cntT]

theorem cnt_zero (x : Option State) : cntT 0 x = (chM x).count s0o := by
  simp [cntT, Tree.gen]

theorem cnt_zero' (s : State) (hs : goodB s = true) :
    cntT 0 (some s) = ((children s).filter (fun c => decide (c = s0st))).length := by
  rw [cnt_zero, Multiset.count_eq_card_filter_eq]
  simp only [chM, chG, hs, if_true, Multiset.filter_coe, Multiset.coe_card, List.filter_map,
    List.length_map]
  congr 1
  apply List.filter_congr
  intro c _
  simp [s0o, eq_comm]

theorem cnt_succ (n : ℕ) (x : Option State) :
    cntT (n + 1) x = (((chG x).filter (fun y => decide (y ≠ s0o))).map (cntT n)).sum := by
  rw [cntT, Function.iterate_succ_apply, tau_single, cnt_list]

theorem minL_le : ∀ (l : List ℕ) (x : ℕ), x ∈ l → minL l ≤ x
  | [], _, h => by simp at h
  | [a], x, h => by simp at h; simp [minL, h]
  | a :: b :: t, x, h => by
    simp only [minL]
    rcases List.mem_cons.mp h with rfl | h
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (minL_le (b :: t) x h)

theorem getD_map_lt {α β : Type*} (l : List α) (f : α → β) (i : ℕ) (hi : i < l.length)
    (d : β) (d' : α) : (l.map f).getD i d = f (l.getD i d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
  simp

theorem sum_ite_filter {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    (l.map (fun c => if p c then 0 else f c)).sum = ((l.filter (fun c => !p c)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h, ih]

theorem sum_ind {α : Type*} (l : List α) (p : α → Bool) :
    (l.map (fun c => if p c then 1 else 0)).sum = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h, ih]; omega

/-- Minorant des premiers retours par l'itération `Cs` sur les vues. -/
theorem Cs_le (H : CertHyp) : ∀ n, ∀ s, goodB s = true →
    (Cs n).getD (vidx (alpha s)) 0 ≤ cntT n (some s)
  | 0, s, hs => by
    obtain ⟨hv, hk⟩ := kids_idx H s hs
    have hgood := (good_children H.chk H.clos s hs).2.2
    have hi : vidx (alpha s) < optIdx.length := by rw [H.optlen]; exact vidx_lt hv
    simp only [Cs, stepC]
    rw [getD_map_lt _ _ _ hi _ []]
    refine le_trans (minL_le _ _ (List.mem_map_of_mem hk)) (le_of_eq ?_)
    simp only [if_true, List.map_map, Function.comp_def]
    rw [cnt_zero' s hs]
    have := sum_ind (children s) (fun c => decide (vidx (alpha c) = i0))
    simp only [decide_eq_true_eq] at this
    rw [this]
    congr 1
    apply List.filter_congr
    intro c hc
    simp [(eq_s0_iff H c (hgood c hc)).symm]
  | n + 1, s, hs => by
    obtain ⟨hv, hk⟩ := kids_idx H s hs
    have hgood := (good_children H.chk H.clos s hs).2.2
    have hi : vidx (alpha s) < optIdx.length := by rw [H.optlen]; exact vidx_lt hv
    simp only [Cs, stepC]
    rw [getD_map_lt _ _ _ hi _ []]
    refine le_trans (minL_le _ _ (List.mem_map_of_mem hk)) ?_
    simp only [Bool.false_eq_true, if_false, List.map_map, Function.comp_def]
    rw [cnt_succ]
    simp only [chG, hs, if_true, List.filter_map, List.map_map, Function.comp_def]
    have h1 := sum_ite_filter (children s) (fun c => decide (vidx (alpha c) = i0))
      (fun c => (Cs n).getD (vidx (alpha c)) 0)
    simp only [decide_eq_true_eq] at h1
    rw [h1]
    have hf : (children s).filter (fun c => !decide (vidx (alpha c) = i0)) =
        (children s).filter (fun c => decide (some c ≠ s0o)) := by
      apply List.filter_congr
      intro c hc
      simp [s0o, (eq_s0_iff H c (hgood c hc)).symm]
    rw [hf]
    apply List.sum_le_sum
    intro c hc
    exact Cs_le H n c (hgood c (List.mem_of_mem_filter hc))

/-- Somme partielle de G(7/10) depuis x. -/
noncomputable def Fz (N : ℕ) (x : Option State) : ℝ :=
  ∑ n ∈ Finset.range N, (cntT n x : ℝ) * (7 / 10 : ℝ) ^ (n + 1)

theorem sum_list_swap {α : Type*} (L : List α) (t : Finset ℕ) (f : ℕ → α → ℝ) :
    ∑ n ∈ t, (L.map (f n)).sum = (L.map (fun c => ∑ n ∈ t, f n c)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Finset.sum_add_distrib, ih]

theorem Fz_succ (N : ℕ) (x : Option State) :
    Fz (N + 1) x = 7 / 10 * (cntT 0 x : ℝ) +
      7 / 10 * (((chG x).filter (fun y => decide (y ≠ s0o))).map (Fz N)).sum := by
  rw [Fz, Finset.sum_range_succ']
  have e : ∀ n, (cntT (n + 1) x : ℝ) * (7 / 10 : ℝ) ^ (n + 1 + 1) =
      (((chG x).filter (fun y => decide (y ≠ s0o))).map
        (fun c => 7 / 10 * ((cntT n c : ℝ) * (7 / 10 : ℝ) ^ (n + 1)))).sum := by
    intro n
    rw [cnt_succ, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply]
    ring
  simp_rw [e]
  rw [sum_list_swap, ← List.sum_map_mul_left]
  simp only [Fz, Finset.mul_sum]
  ring

theorem sum_ite_split {α : Type*} (l : List α) (p : α → Bool) (a : ℝ) (b : α → ℝ) :
    (l.map (fun c => if p c then a else b c)).sum =
      a * (l.filter p).length + ((l.filter (fun c => !p c)).map b).sum := by
  induction l with
  | nil => simp
  | cons c l ih => cases h : p c <;> simp [List.filter_cons, h, ih] <;> ring

theorem getD_rep0 : ∀ (n i : ℕ), (List.replicate n 0).getD i 0 = 0
  | 0, i => by simp
  | n + 1, 0 => by simp [List.replicate_succ]
  | n + 1, i + 1 => by simp only [List.replicate_succ, List.getD_cons_succ]; exact getD_rep0 n i

/-- Minorant de la somme partielle de G(7/10) par l'itération `Hs` sur les vues. -/
theorem Hs_le (H : CertHyp) : ∀ N, ∀ s, goodB s = true →
    ((Hs N).getD (vidx (alpha s)) 0 : ℝ) ≤ 10 ^ N * Fz N (some s)
  | 0, s, hs => by
    simp only [Hs, Fz, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero]
    rw [getD_rep0]; simp
  | N + 1, s, hs => by
    obtain ⟨hv, hk⟩ := kids_idx H s hs
    have hgood := (good_children H.chk H.clos s hs).2.2
    have hi : vidx (alpha s) < optIdx.length := by rw [H.optlen]; exact vidx_lt hv
    simp only [Hs, stepH]
    rw [getD_map_lt _ _ _ hi _ []]
    have hle := minL_le _ _ (List.mem_map_of_mem (f := fun o => (o.map fun j =>
      if j = i0 then 7 * 10 ^ N else 7 * (Hs N).getD j 0).sum) hk)
    refine le_trans (Nat.cast_le.mpr hle) ?_
    rw [List.map_map, Nat.cast_list_sum, List.map_map]
    have step : ∀ c ∈ children s, ((Nat.cast ∘ (fun j => if j = i0 then 7 * 10 ^ N else
        7 * (Hs N).getD j 0) ∘ fun c => vidx (alpha c)) c : ℝ) ≤
        (fun c => if decide (c = s0st) then (7 * 10 ^ N : ℝ) else 7 * 10 ^ N * Fz N (some c)) c := by
      intro c hc
      have hcs := eq_s0_iff H c (hgood c hc)
      simp only [Function.comp_apply]
      by_cases h : c = s0st
      · rw [if_pos (hcs.mp h), if_pos (decide_eq_true h)]
        push_cast; exact le_rfl
      · have h' : vidx (alpha c) ≠ i0 := fun e => h (hcs.mpr e)
        rw [if_neg h', if_neg (by simpa using h)]
        have := Hs_le H N c (hgood c hc)
        push_cast
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left this (by norm_num)
    refine le_trans (List.sum_le_sum step) (le_of_eq ?_)
    rw [sum_ite_split, Fz_succ, cnt_zero' s hs]
    simp only [chG, hs, if_true, List.filter_map, List.map_map, Function.comp_def]
    have hf : (children s).filter (fun c => !decide (c = s0st)) =
        (children s).filter (fun c => decide (some c ≠ s0o)) := by
      apply List.filter_congr; intro c _; simp [s0o]
    rw [hf]
    have hl : ∀ (L : List State) (a b : ℝ), (L.map (fun c => Fz N (some c) * a * b)).sum =
        (L.map (fun c => Fz N (some c))).sum * a * b := by
      intro L a b; induction L with
      | nil => simp
      | cons d L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    simp only [pow_succ]
    ring_nf
    simp only [hl]

/-! ## Formes finales pour `Glue` : K4, g(9), g(10) > 0, K5 -/

theorem g_succ_cnt (n : ℕ) : Tree.g chM s0o (n + 1) = cntT n s0o := Tree.g_succ chM s0o n

theorem idx_s0 (H : CertHyp) : vidx (alpha s0st) = i0 := by rw [alpha_s0, H.vs0i]

theorem k4_final (H : CertHyp) :
    1 ≤ ∑ n ∈ Finset.range 25, (Tree.g chM s0o n : ℝ) * (7 / 10 : ℝ) ^ n := by
  rw [Finset.sum_range_succ']
  have hg0 : Tree.g chM s0o 0 = 0 := by simp [Tree.g]
  simp only [hg0, Nat.cast_zero, zero_mul, add_zero, g_succ_cnt]
  have h1 := Hs_le H 24 s0st H.good0
  rw [idx_s0 H] at h1
  have h2 : (10 : ℝ) ^ 24 ≤ ((Hs 24).getD i0 0 : ℝ) := by exact_mod_cast H.k4
  have h3 : (1 : ℝ) ≤ Fz 24 (some s0st) := by
    by_contra hc
    push_neg at hc
    have : (10 : ℝ) ^ 24 * Fz 24 (some s0st) < 10 ^ 24 := by
      have hp : (0 : ℝ) < 10 ^ 24 := by positivity
      nlinarith
    linarith
  simpa [Fz, s0o] using h3

theorem ga_final (H : CertHyp) : 0 < Tree.g chM s0o 9 ∧ 0 < Tree.g chM s0o 10 := by
  have h8 := Cs_le H 8 s0st H.good0
  have h9 := Cs_le H 9 s0st H.good0
  rw [idx_s0 H] at h8 h9
  rw [g_succ_cnt, g_succ_cnt]
  exact ⟨lt_of_lt_of_le H.ga.1 h8, lt_of_lt_of_le H.ga.2 h9⟩

theorem k5_final (H : CertHyp) : 0 < Tree.b chM s0o {none} 8 := by
  have hf : ({none} : Multiset (Option State)).filter (· ≠ s0o) = {none} := by
    rw [Multiset.filter_singleton, if_pos (by simp [s0o])]
  have hb : Tree.b chM s0o {none} 8 = cntT 7 none := by
    unfold Tree.b
    rw [if_neg (by norm_num), hf, show (8 : ℕ) - 1 = 7 from rfl]
    rfl
  rw [hb, cnt_succ]
  have hl : (chG none).filter (fun y => decide (y ≠ s0o)) = [none, some st1] := by decide
  rw [hl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := Cs_le H 6 st1 H.good1
  have := H.k5
  omega

/-! ## K3 : tailles quadratiques -/

theorem runs_mkU (p : ℕ) (rs : List ℕ) :
    runsAux (List.replicate p (Tok.O 1) ++ chainT (rs ++ [0])) 0 [] = p :: rs ++ [0] := by
  rw [runsAux_rep, runsAux_chain]; simp

theorem mkU_inj {a a' : List Tok} {p p' : ℕ} {rs rs' : List ℕ} (ha : ∀ t ∈ a, isAB t = true)
    (ha' : ∀ t ∈ a', isAB t = true) (h : mkU a p rs = mkU a' p' rs') :
    a = a' ∧ p = p' ∧ rs = rs' := by
  obtain ⟨h1, h2⟩ := takeWhile_mkU a ha p rs
  obtain ⟨h1', h2'⟩ := takeWhile_mkU a' ha' p' rs'
  have ea : a = a' := by rw [← h1, ← h1', h]
  have ed : List.replicate p (Tok.O 1) ++ chainT (rs ++ [0]) =
      List.replicate p' (Tok.O 1) ++ chainT (rs' ++ [0]) := by rw [← h2, ← h2', h]
  have er : p :: rs ++ [0] = p' :: rs' ++ [0] := by rw [← runs_mkU, ← runs_mkU, ed]
  simp only [List.cons_append, List.cons.injEq, List.append_cancel_right_eq] at er
  exact ⟨ea, er.1, er.2⟩

def SzS (B : ℕ) (s : State) : Prop :=
  goodB s = true ∧ ∀ a p rs, s.1 = mkU a p rs → (∀ t ∈ a, isAB t = true) → SzB B p rs

theorem SzB_mono {B B' p : ℕ} {rs : List ℕ} (h : B ≤ B') (hs : SzB B p rs) : SzB B' p rs := by
  obtain ⟨h1, h2, h3⟩ := hs
  exact ⟨by omega, fun r hr => by have := h2 r hr; omega, by omega⟩

theorem SzS_mono {B B' : ℕ} {s : State} (h : B ≤ B') (hs : SzS B s) : SzS B' s :=
  ⟨hs.1, fun a p rs e ha => SzB_mono h (hs.2 a p rs e ha)⟩

theorem SzS_of (s : State) (hg : goodB s = true) (a : List Tok) (p : ℕ) (rs : List ℕ)
    (e : s.1 = mkU a p rs) (ha : ∀ t ∈ a, isAB t = true) (B : ℕ) (hS : SzB B p rs) : SzS B s := by
  refine ⟨hg, fun a' p' rs' e' ha' => ?_⟩
  obtain ⟨-, rfl, rfl⟩ := mkU_inj ha ha' (e.symm.trans e')
  exact hS

theorem alpha_good (s : State) (hg : goodB s = true) : ∃ a p rs, s.1 = mkU a p rs ∧
    (∀ t ∈ a, isAB t = true) ∧ Ic p rs ∧ alpha s = viewOf a p rs s.2 ∧ alpha s ∈ allV := by
  obtain ⟨a, p, rs, e, hab, hI, hv⟩ := good_spec s hg
  refine ⟨a, p, rs, e, hab, hI, ?_, hv⟩
  rcases s with ⟨u, R⟩
  simp only at e
  subst e
  exact alpha_mkU a hab p rs R

theorem SzS_children (H : CertHyp) (B : ℕ) (hB : 18 ≤ B) (s : State) (hs : SzS B s) :
    ∀ c ∈ children s, SzS (B + 1) c := by
  obtain ⟨hg, hsz⟩ := hs
  obtain ⟨a, p, rs, e, hab, hI, hal, hv⟩ := alpha_good s hg
  have hchk := H.chk _ hv
  have hszv := H.sz _ hv
  rw [hal] at hchk hszv
  have hgood := (good_children H.chk H.clos s hg).2.2
  intro c hc
  have hc' : c ∈ children (mkU a p rs, s.2) := by
    have : s = (mkU a p rs, s.2) := Prod.ext e rfl
    rwa [this] at hc
  obtain ⟨a1, p1, rs1, e1, hab1, hS1⟩ :=
    size_mkU a hab p rs s.2 hI hchk hszv B hB (hsz a p rs e hab) c hc'
  exact SzS_of c (hgood c hc) a1 p1 rs1 e1 hab1 _ hS1

theorem children_ne (H : CertHyp) (s : State) (hs : goodB s = true) : children s ≠ [] := by
  obtain ⟨hv, hk⟩ := kids_idx H s hs
  intro h
  rw [h] at hk
  exact H.ne _ (vidx_lt hv) _ hk rfl

theorem chainT_len : ∀ l : List ℕ, (chainT l).length = l.length + l.sum
  | [] => rfl
  | r :: l => by
    simp only [chainT, List.length_cons, List.length_append, List.length_replicate, chainT_len l,
      List.sum_cons]
    omega

theorem len_flat_word : ∀ u : List Tok, (u.flatMap word).length ≤ 2 * u.length
  | [] => by simp
  | t :: u => by
    have ih := len_flat_word u
    have ht : (word t).length ≤ 2 := by cases t <;> simp [word]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- Longueur (en lettres) de l'unité d'un état. -/
def lenS (s : State) : ℕ := (s.1.flatMap word).length

theorem lenS_bound (H : CertHyp) (B : ℕ) (s : State) (hs : SzS B s) :
    lenS s ≤ 2 * (B * B + 2 * B + 6) := by
  obtain ⟨hg, hsz⟩ := hs
  obtain ⟨a, p, rs, e, hab, -, hal, hv⟩ := alpha_good s hg
  have hszv := H.sz _ hv
  rw [hal] at hszv
  have ha5 : a.length ≤ 5 := by
    simp only [szOK, Bool.and_eq_true, decide_eq_true_eq] at hszv
    exact hszv.1
  obtain ⟨hp, hr, hl⟩ := hsz a p rs e hab
  have hsum : rs.sum ≤ rs.length * B := by
    have := List.sum_le_card_nsmul rs B hr
    simpa using this
  have hmul : rs.length * B ≤ B * B := Nat.mul_le_mul_right B hl
  have h1 := len_flat_word s.1
  have h2 : s.1.length = a.length + p + (rs.length + 1 + rs.sum) := by
    rw [e, mkU]
    simp only [List.length_append, List.length_replicate, chainT_len, List.length_singleton,
      List.sum_append, List.sum_singleton]
    omega
  unfold lenS
  omega

theorem s0_mkU : s0st.1 = mkU [.B, .B, .A, .A] 0 [0] := rfl
theorem st1_mkU : st1.1 = mkU [.B] 1 [] := rfl

theorem SzS_s0 (H : CertHyp) : SzS 18 s0st :=
  SzS_of s0st H.good0 _ _ _ s0_mkU (by decide) 18 (by refine ⟨by omega, ?_, by simp⟩; simp)

theorem SzS_st1 (H : CertHyp) : SzS 18 st1 :=
  SzS_of st1 H.good1 _ _ _ st1_mkU (by decide) 18 (by refine ⟨by omega, ?_, by simp⟩; simp)

/-- Tous les sommets de la génération k (depuis la racine) ont la taille k + 18. -/
def PT (k : ℕ) : Option State → Prop
  | none => True
  | some s => SzS (k + 18) s

theorem PT_gen (H : CertHyp) : ∀ k, ∀ x ∈ TreeSeq.gen chG none k, PT k x
  | 0, x, hx => by
    simp only [TreeSeq.gen, List.mem_singleton] at hx
    subst hx; trivial
  | k + 1, x, hx => by
    simp only [TreeSeq.gen, List.mem_flatMap] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hP := PT_gen H k y hy
    cases y with
    | none =>
      simp only [chG, List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with rfl | rfl
      · trivial
      · exact SzS_mono (by omega) (SzS_st1 H)
    | some s =>
      simp only [PT] at hP
      simp only [chG, hP.1, if_true, List.mem_map] at hxy
      obtain ⟨c, hc, rfl⟩ := hxy
      exact SzS_children H (k + 18) (by omega) s hP c hc

theorem chG_root : ∃ t0 t, chG none = none :: t0 :: t := ⟨some st1, [], rfl⟩

theorem chG_ne (H : CertHyp) : ∀ k, ∀ x ∈ TreeSeq.gen chG none k, chG x ≠ [] := by
  intro k x hx
  have hP := PT_gen H k x hx
  cases x with
  | none => simp [chG]
  | some s =>
    simp only [PT] at hP
    simp only [chG, hP.1, if_true, ne_eq, List.map_eq_nil_iff]
    exact children_ne H s hP.1

/-- Longueur en lettres d'un sommet de l'arbre (≥ 1). -/
def lenO : Option State → ℕ
  | none => 4
  | some s => max 1 (lenS s)

theorem quad (k : ℕ) : 2 * ((k + 18) * (k + 18) + 2 * (k + 18) + 6) ≤ 1000 * (k + 1) ^ 2 := by
  nlinarith

theorem lenO_le (H : CertHyp) (k : ℕ) (x : Option State) (hx : PT k x) :
    lenO x ≤ 1000 * (k + 1) ^ 2 := by
  have hq := quad k
  have hpos : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  cases x with
  | none => simp only [lenO]; omega
  | some s =>
    have := lenS_bound H (k + 18) s hx
    simp only [lenO]
    omega

/-- **K3** pour la suite σ. -/
theorem k3_final (H : CertHyp) (k i : ℕ) (hi : i < (TreeSeq.cnt chG none)^[k] 1) :
    (lenO (TreeSeq.sig chG none i) : ℝ) ≤ 1000 * ((k : ℝ) + 1) ^ 2 := by
  have hm := TreeSeq.mem_gen_of_lt chG_root (chG_ne H) k i hi
  have := lenO_le H k _ (PT_gen H k _ hm)
  exact_mod_cast this

/-- Les descendants tabous de s₀ à la profondeur n ont la taille n + 18. -/
theorem PT_tau (H : CertHyp) : ∀ n, ∀ v ∈ (Tree.tau chM s0o)^[n] {s0o}, PT n v
  | 0, v, hv => by
    simp only [Function.iterate_zero, id, Multiset.mem_singleton] at hv
    subst hv
    exact SzS_s0 H
  | n + 1, v, hv => by
    rw [Function.iterate_succ_apply'] at hv
    simp only [Tree.tau, Tree.gen, Multiset.mem_filter, Multiset.mem_bind] at hv
    obtain ⟨⟨y, hy, hvy⟩, hne⟩ := hv
    have hP := PT_tau H n y hy
    cases y with
    | none =>
      simp only [chM, chG, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hvy
      rcases hvy with rfl | rfl
      · trivial
      · exact SzS_mono (by omega) (SzS_st1 H)
    | some s =>
      simp only [PT] at hP
      simp only [chM, chG, hP.1, if_true, Multiset.mem_coe, List.mem_map] at hvy
      obtain ⟨c, hc, rfl⟩ := hvy
      exact SzS_children H (n + 18) (by omega) s hP c hc

theorem k3s_final (H : CertHyp) (n : ℕ) (v : Option State)
    (hv : v ∈ (Tree.tau chM s0o)^[n] {s0o}) : (lenO v : ℝ) ≤ 1000 * ((n : ℝ) + 1) ^ 2 := by
  have := lenO_le H n v (PT_tau H n v hv)
  exact_mod_cast this

end OMA.S_oeis_a289176


-- ===== Certs.lean =====

/-!
# OEIS A289176 — certificats finis sur les vues (K2, K4, g(a) > 0, ≤ 3 enfants)

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

À compiler après `Blocks.lean`, `R2.lean`, `ViewsData.lean`, `CertDefs.lean`. Données : `scripts/closure_gen.py`
(paramètres θ = 139/100, z₁ = 7/10, profondeur 24 ; voir `scripts/certs.py`).
-/

namespace OMA.S_oeis_a289176

theorem vs0_idx : vidx vs0 = i0 := by decide +kernel

theorem optIdx_len : optIdx.length = allV.length ∧ wts.length = allV.length := by decide +kernel

theorem optIdx_ok : ∀ A ∈ allV, ∀ o ∈ vkidsG A, o.map vidx ∈ optIdx.getD (vidx A) [] := by
  decide +kernel

theorem k2_ok : ∀ i < allV.length, ∀ o ∈ optIdx.getD i [],
    100 * ((o.filter (· ≠ i0)).map (fun j => wts.getD j 0)).sum ≤ 139 * wts.getD i 0 := by
  decide +kernel

theorem wts_pos : ∀ i < allV.length, 1 ≤ wts.getD i 0 := by decide +kernel

theorem len3 : ∀ i < allV.length, ∀ o ∈ optIdx.getD i [], o.length ≤ 3 := by decide +kernel

theorem k4_ok : 10 ^ 24 ≤ (Hs 24).getD i0 0 := by decide +kernel

theorem ga_ok : 0 < (Cs 8).getD i0 0 ∧ 0 < (Cs 9).getD i0 0 := by decide +kernel

theorem sz_ok : ∀ A ∈ allV, szOK A = true := by decide +kernel

theorem good_st1 : goodB st1 = true := by decide +kernel

theorem good_s0 : goodB s0st = true := by decide +kernel

theorem k5_ok : 0 < (Cs 6).getD (vidx (alpha st1)) 0 := by decide +kernel

theorem i0_lt : i0 < allV.length := by decide +kernel

theorem ne_ok : ∀ i < allV.length, ∀ o ∈ optIdx.getD i [], o ≠ [] := by decide +kernel

end OMA.S_oeis_a289176


-- ===== Renewal.lean =====

/-!
# Théorème de renouvellement discret (Erdős–Feller–Pollard)

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Cadre : p, b, u : ℕ → ℝ, p 0 = 0, p ≥ 0, Σ p = 1, b ≥ 0 sommable, et
  u n = b n + Σ_{k ≤ n} p k · u (n − k).
Théorème `Renewal.renewal` (accepté par Lean, axiomes standard) : si p a > 0 et p (a+1) > 0
pour un a ≥ 1 (apériodicité) et si Σ r_k < ∞ (r_k = 1 − Σ_{j ≤ k} p j, moyenne finie), alors
  u n → (Σ b) / (Σ r_k).
Plan : identité des queues ; propagation de « u_n proche de limsup (liminf) » vers u_{n−k}
pour k dans le support ; Frobenius (a, a+1) pour couvrir une fenêtre ; assemblage par
L·μ ≤ Σ b ≤ ℓ·μ et ℓ ≤ L.
-/

namespace Renewal

open Finset

variable (p b u : ℕ → ℝ)

/-- Queue de p : r k = 1 − Σ_{j ≤ k} p j (= Σ_{j > k} p j quand Σ p = 1). -/
noncomputable def tail (k : ℕ) : ℝ := 1 - ∑ j ∈ range (k + 1), p j

/-- Hypothèses de l'équation de renouvellement. -/
structure Hyp : Prop where
  p0 : p 0 = 0
  pnn : ∀ k, 0 ≤ p k
  psum : HasSum p 1
  bnn : ∀ n, 0 ≤ b n
  eq : ∀ n, u n = b n + ∑ k ∈ range (n + 1), p k * u (n - k)

variable {p b u}

theorem u_nonneg (h : Hyp p b u) : ∀ n, 0 ≤ u n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h.eq n]
    apply add_nonneg (h.bnn n)
    apply sum_nonneg
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [h.p0]
    · exact mul_nonneg (h.pnn k) (ih (n - k) (by simp at hk; omega))

theorem tail_succ (k : ℕ) : tail p k = tail p (k + 1) + p (k + 1) := by
  simp [tail, sum_range_succ]; ring

theorem tail_zero (h : Hyp p b u) : tail p 0 = 1 := by
  simp [tail, h.p0]

/-- Les sommes partielles de p sont ≤ 1. -/
theorem partial_le_one (h : Hyp p b u) (n : ℕ) : ∑ j ∈ range n, p j ≤ 1 := by
  have := sum_le_hasSum (range n) (fun j _ => h.pnn j) h.psum
  simpa using this

theorem partial_le_one' (h : Hyp p b u) (s : Finset ℕ) : ∑ j ∈ s, p j ≤ 1 :=
  sum_le_hasSum s (fun j _ => h.pnn j) h.psum

theorem tail_nonneg (h : Hyp p b u) (k : ℕ) : 0 ≤ tail p k := by
  have := partial_le_one h (k + 1)
  simp [tail]; linarith

/-- **Identité des queues** : Σ_{k ≤ n} r_k u_{n−k} = Σ_{j ≤ n} b_j. -/
theorem tail_identity (h : Hyp p b u) : ∀ n,
    ∑ k ∈ range (n + 1), tail p k * u (n - k) = ∑ j ∈ range (n + 1), b j := by
  intro n
  induction n with
  | zero =>
    have e := h.eq 0
    simp [h.p0] at e
    simp [tail_zero h, e]
  | succ n ih =>
    -- S(n+1) = r_0 u_{n+1} + Σ_{k=1}^{n+1} r_k u_{n+1-k}
    rw [sum_range_succ' (fun k => tail p k * u (n + 1 - k)), tail_zero h, one_mul]
    rw [Nat.sub_zero, h.eq (n + 1), sum_range_succ' (fun k => p k * u (n + 1 - k)), h.p0, zero_mul,
      add_zero]
    rw [sum_range_succ (fun j => b j), ← ih]
    have : ∀ k ∈ range (n + 1),
        tail p (k + 1) * u (n + 1 - (k + 1)) + p (k + 1) * u (n + 1 - (k + 1)) =
          tail p k * u (n - k) := by
      intro k _
      rw [tail_succ (p := p) k]
      have : n + 1 - (k + 1) = n - k := by omega
      rw [this]; ring
    rw [← sum_congr rfl this, sum_add_distrib]
    ring

/-- **Borne** : u n ≤ Σ_{j ≤ n} b j. -/
theorem u_le (h : Hyp p b u) (n : ℕ) : u n ≤ ∑ j ∈ range (n + 1), b j := by
  rw [← tail_identity h n, sum_range_succ' (fun k => tail p k * u (n - k)), tail_zero h, one_mul]
  have : 0 ≤ ∑ k ∈ range n, tail p (k + 1) * u (n - (k + 1)) :=
    sum_nonneg (fun k _ => mul_nonneg (tail_nonneg h _) (u_nonneg h _))
  simp only [Nat.sub_zero]; linarith

/-! ## Propagation (forme quantitative) -/

/-- La masse de p au-delà de T, restreinte à ]T, n], est ≤ tail p T. -/
theorem sum_Ioc_le_tail (h : Hyp p b u) (T n : ℕ) :
    ∑ i ∈ Ioc T n, p i ≤ tail p T := by
  have hsub : ∑ i ∈ range (T + 1), p i + ∑ i ∈ Ioc T n, p i ≤ 1 := by
    have hdisj : Disjoint (range (T + 1)) (Ioc T n) := by
      rw [Finset.disjoint_left]; intro i hi hi'; simp at hi hi'; omega
    rw [← sum_union hdisj]
    exact partial_le_one' h _
  simp [tail]; linarith

/-- **Majoration découpée** de u n. -/
theorem u_upper_split (h : Hyp p b u) {M L η : ℝ} {N0 T k n : ℕ}
    (hM : ∀ m, u m ≤ M) (hL : ∀ m, N0 ≤ m → u m ≤ L + η) (hLη : 0 ≤ L + η)
    (hk : k ≤ T) (hn : N0 + T ≤ n) :
    u n ≤ b n + p k * u (n - k) + (1 - p k) * (L + η) + M * tail p T := by
  rw [h.eq n]
  have hT : T + 1 ≤ n + 1 := by omega
  -- découpage range (n+1) = range (T+1) ∪ Ioc T n
  have hsplit : range (n + 1) = range (T + 1) ∪ Ioc T n := by
    ext i; simp; omega
  have hdisj : Disjoint (range (T + 1)) (Ioc T n) := by
    rw [Finset.disjoint_left]; intro i hi hi'; simp at hi hi'; omega
  rw [hsplit, sum_union hdisj]
  -- terme k sorti de range (T+1)
  have hkmem : k ∈ range (T + 1) := by simp; omega
  rw [← add_sum_erase _ _ hkmem]
  -- termes i ≤ T, i ≠ k : u (n - i) ≤ L + η
  have h1 : ∑ i ∈ (range (T + 1)).erase k, p i * u (n - i) ≤
      (∑ i ∈ (range (T + 1)).erase k, p i) * (L + η) := by
    rw [sum_mul]
    apply sum_le_sum; intro i hi
    have hi' : i ≤ T := by simp at hi; omega
    exact mul_le_mul_of_nonneg_left (hL _ (by omega)) (h.pnn i)
  have h2 : ∑ i ∈ (range (T + 1)).erase k, p i ≤ 1 - p k := by
    have := partial_le_one' h (range (T + 1))
    rw [← add_sum_erase _ _ hkmem] at this; linarith
  have h3 : ∑ i ∈ Ioc T n, p i * u (n - i) ≤ M * tail p T := by
    calc ∑ i ∈ Ioc T n, p i * u (n - i) ≤ ∑ i ∈ Ioc T n, p i * M :=
          sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hM _) (h.pnn i))
      _ = (∑ i ∈ Ioc T n, p i) * M := by rw [sum_mul]
      _ ≤ tail p T * M := by
          apply mul_le_mul_of_nonneg_right (sum_Ioc_le_tail h T n)
          exact le_trans (u_nonneg h 0) (hM 0)
      _ = M * tail p T := by ring
  have h4 : (∑ i ∈ (range (T + 1)).erase k, p i) * (L + η) ≤ (1 - p k) * (L + η) :=
    mul_le_mul_of_nonneg_right h2 hLη
  linarith

/-- **Propagation** : si u n ≥ L − δ, alors p_k · u (n − k) ≥ p_k L − δ − b n − η − M · tail p T. -/
theorem propagate (h : Hyp p b u) {M L η δ : ℝ} {N0 T k n : ℕ}
    (hM : ∀ m, u m ≤ M) (hL : ∀ m, N0 ≤ m → u m ≤ L + η) (hL0 : 0 ≤ L) (hη : 0 ≤ η)
    (hk : k ≤ T) (hn : N0 + T ≤ n) (hun : L - δ ≤ u n) :
    p k * L - δ - b n - η - M * tail p T ≤ p k * u (n - k) := by
  have := u_upper_split h hM hL (by linarith) hk hn
  have hpk : p k ≤ 1 := by
    have := partial_le_one' h {k}; simpa using this
  nlinarith [h.pnn k]

/-! ## Représentation de Frobenius et itération -/

/-- Tout k ≥ a(a − 1) est somme de x copies de a et y copies de a + 1 (a ≥ 1). -/
theorem frobenius_consecutive (a k : ℕ) (ha : 1 ≤ a) (hk : a * (a - 1) ≤ k) :
    ∃ x y : ℕ, k = x * a + y * (a + 1) := by
  set q := k / a with hq_def
  set r := k % a with hr_def
  have hr : r < a := Nat.mod_lt _ (by omega)
  have hdiv : a * q + r = k := Nat.div_add_mod k a
  have hqr : r ≤ q := by
    by_contra hlt
    push_neg at hlt
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · have : a = 1 := by omega
      subst this; omega
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
      have hq' : q ≤ c := by omega
      have hr' : r ≤ c + 1 := by omega
      have : (c + 2) * q + r < (c + 2) * (c + 2 - 1) := by
        have e : c + 2 - 1 = c + 1 := by omega
        rw [e]; nlinarith
      omega
  refine ⟨q - r, r, ?_⟩
  calc k = a * q + r := hdiv.symm
    _ = ((q - r) + r) * a + r := by rw [Nat.sub_add_cancel hqr]; ring
    _ = (q - r) * a + r * (a + 1) := by ring

/-- Déficit après m pas : d ↦ (d + c) / pmin, itéré m fois. -/
noncomputable def defi (pmin c : ℝ) : ℕ → ℝ → ℝ
  | 0, d => d
  | m + 1, d => defi pmin c m ((d + c) / pmin)

theorem defi_nonneg (pmin c : ℝ) (hp : 0 < pmin) (hc : 0 ≤ c) : ∀ m d, 0 ≤ d → 0 ≤ defi pmin c m d
  | 0, d, hd => hd
  | m + 1, d, hd => defi_nonneg pmin c hp hc m _ (div_nonneg (by linarith) hp.le)

/-- Un pas de propagation, sous forme de déficit. -/
theorem propagate_step (h : Hyp p b u) {M L η β δ pmin : ℝ} {N0 T s n : ℕ}
    (hM : ∀ m, u m ≤ M) (hL : ∀ m, N0 ≤ m → u m ≤ L + η) (hL0 : 0 ≤ L) (hη : 0 ≤ η)
    (hβ : ∀ m, N0 ≤ m → b m ≤ β) (hpmin : 0 < pmin) (hδ : 0 ≤ δ)
    (hs : s ≤ T) (hps : pmin ≤ p s) (hn : N0 + T ≤ n) (hun : L - δ ≤ u n) :
    L - (δ + (β + η + M * tail p T)) / pmin ≤ u (n - s) := by
  have hprop := propagate h hM hL hL0 hη hs hn hun
  have hbn := hβ n (by omega)
  have hMt : 0 ≤ M * tail p T :=
    mul_nonneg (le_trans (u_nonneg h 0) (hM 0)) (tail_nonneg h T)
  have hβ0 : 0 ≤ β := le_trans (h.bnn n) hbn
  set X := δ + (β + η + M * tail p T) with hX
  have hX0 : 0 ≤ X := by positivity
  have hps0 : 0 < p s := lt_of_lt_of_le hpmin hps
  -- p_s · u(n − s) ≥ p_s L − X
  have h1 : p s * L - X ≤ p s * u (n - s) := by linarith
  -- donc u(n − s) ≥ L − X / p_s ≥ L − X / pmin
  have h2 : L - X / p s ≤ u (n - s) := by
    have key : L - X / p s = (p s * L - X) / p s := by field_simp
    rw [key, div_le_iff₀ hps0]; linarith
  have h3 : X / p s ≤ X / pmin := div_le_div_of_nonneg_left hX0 hpmin hps
  linarith

/-- **Itération de la propagation** le long d'une liste de pas. -/
theorem propagate_iter (h : Hyp p b u) {M L η β pmin : ℝ} {N0 T : ℕ}
    (hM : ∀ m, u m ≤ M) (hL : ∀ m, N0 ≤ m → u m ≤ L + η) (hL0 : 0 ≤ L) (hη : 0 ≤ η)
    (hβ : ∀ m, N0 ≤ m → b m ≤ β) (hpmin : 0 < pmin) :
    ∀ (steps : List ℕ) (n : ℕ) (δ : ℝ), 0 ≤ δ → (∀ s ∈ steps, s ≤ T ∧ pmin ≤ p s) →
      N0 + T + steps.sum ≤ n → L - δ ≤ u n →
      L - defi pmin (β + η + M * tail p T) steps.length δ ≤ u (n - steps.sum)
  | [], n, δ, _, _, _, hun => by simpa [defi] using hun
  | s :: ss, n, δ, hδ, hst, hn, hun => by
    have hs := hst s (by simp)
    have hstep := propagate_step h hM hL hL0 hη hβ hpmin hδ hs.1 hs.2 (by simp at hn; omega) hun
    have hβ0 : 0 ≤ β := le_trans (h.bnn N0) (hβ N0 le_rfl)
    have hMt : 0 ≤ M * tail p T :=
      mul_nonneg (le_trans (u_nonneg h 0) (hM 0)) (tail_nonneg h T)
    have hδ' : 0 ≤ (δ + (β + η + M * tail p T)) / pmin := div_nonneg (by positivity) hpmin.le
    have ih := propagate_iter h hM hL hL0 hη hβ hpmin ss (n - s) _ hδ'
      (fun t ht => hst t (by simp [ht])) (by simp at hn; omega) hstep
    have e : n - s - ss.sum = n - (s :: ss).sum := by simp; omega
    rw [e] at ih
    simpa [defi] using ih

/-! ## Propagation pour la limite inférieure -/

/-- **Minoration découpée** de u n. -/
theorem u_lower_split (h : Hyp p b u) {E : ℝ} {N0 T k n : ℕ}
    (hE : ∀ m, N0 ≤ m → E ≤ u m) (hE0 : 0 ≤ E) (hk : k ≤ T) (hn : N0 + T ≤ n) :
    p k * u (n - k) + (1 - tail p T - p k) * E ≤ u n := by
  rw [h.eq n]
  have hsplit : range (n + 1) = range (T + 1) ∪ Ioc T n := by
    ext i; simp; omega
  have hdisj : Disjoint (range (T + 1)) (Ioc T n) := by
    rw [Finset.disjoint_left]; intro i hi hi'; simp at hi hi'; omega
  rw [hsplit, sum_union hdisj]
  have hkmem : k ∈ range (T + 1) := by simp; omega
  rw [← add_sum_erase _ _ hkmem]
  have h1 : (∑ i ∈ (range (T + 1)).erase k, p i) * E ≤
      ∑ i ∈ (range (T + 1)).erase k, p i * u (n - i) := by
    rw [sum_mul]
    apply sum_le_sum; intro i hi
    have hi' : i ≤ T := by simp at hi; omega
    exact mul_le_mul_of_nonneg_left (hE _ (by omega)) (h.pnn i)
  have h2 : ∑ i ∈ (range (T + 1)).erase k, p i = 1 - tail p T - p k := by
    have e := add_sum_erase (range (T + 1)) p hkmem
    simp only [tail]; linarith
  have h3 : 0 ≤ ∑ i ∈ Ioc T n, p i * u (n - i) :=
    sum_nonneg (fun i _ => mul_nonneg (h.pnn i) (u_nonneg h _))
  rw [h2] at h1
  linarith [h.bnn n]

/-- Un pas de propagation vers le bas : si u n ≤ η + δ, alors u (n − s) ≤ η + (δ + ζ + r_T η)/pmin. -/
theorem propagate_step_low (h : Hyp p b u) {η ζ δ pmin : ℝ} {N0 T s n : ℕ}
    (hE : ∀ m, N0 ≤ m → η - ζ ≤ u m) (hηζ : 0 ≤ η - ζ) (hζ : 0 ≤ ζ) (hpmin : 0 < pmin)
    (hδ : 0 ≤ δ) (hs : s ≤ T) (hps : pmin ≤ p s) (hn : N0 + T ≤ n) (hun : u n ≤ η + δ) :
    u (n - s) ≤ η + (δ + (ζ + tail p T * η)) / pmin := by
  have hlow := u_lower_split h hE hηζ hs hn
  have hps0 : 0 < p s := lt_of_lt_of_le hpmin hps
  have ht0 := tail_nonneg h T
  have hη0 : 0 ≤ η := by linarith
  set X := δ + (ζ + tail p T * η) with hX
  have hX0 : 0 ≤ X := by positivity
  -- p_s u(n − s) ≤ p_s η + X
  have h1 : p s * u (n - s) ≤ p s * η + X := by nlinarith
  have h2 : u (n - s) ≤ η + X / p s := by
    have key : η + X / p s = (p s * η + X) / p s := by field_simp
    rw [key, le_div_iff₀ hps0]; linarith
  have h3 : X / p s ≤ X / pmin := div_le_div_of_nonneg_left hX0 hpmin hps
  linarith

/-- **Itération de la propagation vers le bas.** -/
theorem propagate_iter_low (h : Hyp p b u) {η ζ pmin : ℝ} {N0 T : ℕ}
    (hE : ∀ m, N0 ≤ m → η - ζ ≤ u m) (hηζ : 0 ≤ η - ζ) (hζ : 0 ≤ ζ) (hpmin : 0 < pmin) :
    ∀ (steps : List ℕ) (n : ℕ) (δ : ℝ), 0 ≤ δ → (∀ s ∈ steps, s ≤ T ∧ pmin ≤ p s) →
      N0 + T + steps.sum ≤ n → u n ≤ η + δ →
      u (n - steps.sum) ≤ η + defi pmin (ζ + tail p T * η) steps.length δ
  | [], n, δ, _, _, _, hun => by simpa [defi] using hun
  | s :: ss, n, δ, hδ, hst, hn, hun => by
    have hs := hst s (by simp)
    have hstep := propagate_step_low h hE hηζ hζ hpmin hδ hs.1 hs.2 (by simp at hn; omega) hun
    have hη0 : 0 ≤ η := by linarith
    have hδ' : 0 ≤ (δ + (ζ + tail p T * η)) / pmin :=
      div_nonneg (by have := tail_nonneg h T; positivity) hpmin.le
    have ih := propagate_iter_low h hE hηζ hζ hpmin ss (n - s) _ hδ'
      (fun t ht => hst t (by simp [ht])) (by simp at hn; omega) hstep
    have e : n - s - ss.sum = n - (s :: ss).sum := by simp; omega
    rw [e] at ih
    simpa [defi] using ih

/-! ## Fenêtres -/

theorem defi_le (pmin c : ℝ) (hp : 0 < pmin) (hp1 : pmin ≤ 1) (hc : 0 ≤ c) :
    ∀ m d, 0 ≤ d → defi pmin c m d ≤ (d + m * c) / pmin ^ m
  | 0, d, _ => by simp [defi]
  | m + 1, d, hd => by
    simp only [defi]
    have hd' : 0 ≤ (d + c) / pmin := div_nonneg (by linarith) hp.le
    have ih := defi_le pmin c hp hp1 hc m ((d + c) / pmin) hd'
    have hmc : (m : ℝ) * c ≤ (m : ℝ) * c / pmin := le_div_self (by positivity) hp hp1
    have hpm : 0 < pmin ^ m := pow_pos hp m
    calc defi pmin c m ((d + c) / pmin) ≤ ((d + c) / pmin + m * c) / pmin ^ m := ih
      _ ≤ ((d + c) / pmin + m * c / pmin) / pmin ^ m := by gcongr
      _ = (d + ((m + 1 : ℕ) : ℝ) * c) / pmin ^ (m + 1) := by
          rw [pow_succ]; push_cast; field_simp; ring

/-- La borne (d + m c)/pmin^m croît avec m. -/
theorem bound_mono (pmin c d : ℝ) (hp : 0 < pmin) (hp1 : pmin ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {m m' : ℕ} (hm : m ≤ m') : (d + m * c) / pmin ^ m ≤ (d + m' * c) / pmin ^ m' := by
  have h1 : (d + m * c) ≤ (d + m' * c) := by
    have : (m : ℝ) ≤ m' := by exact_mod_cast hm
    nlinarith
  have h2 : pmin ^ m' ≤ pmin ^ m := pow_le_pow_of_le_one hp.le hp1 hm
  have h3 : 0 < pmin ^ m' := pow_pos hp m'
  calc (d + m * c) / pmin ^ m ≤ (d + m * c) / pmin ^ m' :=
        div_le_div_of_nonneg_left (by positivity) h3 h2
    _ ≤ (d + m' * c) / pmin ^ m' := by gcongr

/-- Liste de pas réalisant j = x·a + y·(a+1). -/
theorem steps_of (a x y : ℕ) :
    (List.replicate x a ++ List.replicate y (a + 1)).sum = x * a + y * (a + 1) ∧
    (List.replicate x a ++ List.replicate y (a + 1)).length = x + y := by
  simp [List.sum_replicate]

/-- **Fenêtre vers le haut.** -/
theorem window_up (h : Hyp p b u) {M L η β δ pmin : ℝ} {N0 T a K n : ℕ}
    (hM : ∀ m, u m ≤ M) (hL : ∀ m, N0 ≤ m → u m ≤ L + η) (hL0 : 0 ≤ L) (hη : 0 ≤ η)
    (hβ : ∀ m, N0 ≤ m → b m ≤ β) (hpmin : 0 < pmin) (hpmin1 : pmin ≤ 1)
    (ha : 1 ≤ a) (hpa : pmin ≤ p a) (hpa1 : pmin ≤ p (a + 1)) (haT : a + 1 ≤ T) (hδ : 0 ≤ δ)
    (hn : N0 + T + (a * (a - 1) + K) ≤ n) (hun : L - δ ≤ u n) :
    ∀ j, a * (a - 1) ≤ j → j < a * (a - 1) + K →
      L - (δ + (a * (a - 1) + K : ℕ) * (β + η + M * tail p T)) / pmin ^ (a * (a - 1) + K) ≤ u (n - j) := by
  intro j hj1 hj2
  obtain ⟨x, y, hxy⟩ := frobenius_consecutive a j ha hj1
  obtain ⟨hsum, hlen⟩ := steps_of a x y
  set steps := List.replicate x a ++ List.replicate y (a + 1)
  have hst : ∀ s ∈ steps, s ≤ T ∧ pmin ≤ p s := by
    intro s hs
    simp [steps, List.mem_replicate] at hs
    rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨by omega, hpa⟩
    · exact ⟨haT, hpa1⟩
  have hβ0 : 0 ≤ β := le_trans (h.bnn N0) (hβ N0 le_rfl)
  have hc : 0 ≤ β + η + M * tail p T := by
    have := mul_nonneg (le_trans (u_nonneg h 0) (hM 0)) (tail_nonneg h T); linarith
  have hit := propagate_iter h hM hL hL0 hη hβ hpmin steps n δ hδ hst
    (by rw [hsum, ← hxy]; omega) hun
  rw [hsum, ← hxy] at hit
  rw [hlen] at hit
  have hxyj : x + y ≤ a * (a - 1) + K := by
    have : x + y ≤ j := by rw [hxy]; nlinarith
    omega
  have h1 := defi_le pmin _ hpmin hpmin1 hc (x + y) δ hδ
  have h2 := bound_mono pmin _ δ hpmin hpmin1 hc hδ hxyj
  push_cast at h1 h2 ⊢
  linarith

/-- **Fenêtre vers le bas.** -/
theorem window_low (h : Hyp p b u) {η ζ δ pmin : ℝ} {N0 T a K n : ℕ}
    (hE : ∀ m, N0 ≤ m → η - ζ ≤ u m) (hηζ : 0 ≤ η - ζ) (hζ : 0 ≤ ζ)
    (hpmin : 0 < pmin) (hpmin1 : pmin ≤ 1)
    (ha : 1 ≤ a) (hpa : pmin ≤ p a) (hpa1 : pmin ≤ p (a + 1)) (haT : a + 1 ≤ T) (hδ : 0 ≤ δ)
    (hn : N0 + T + (a * (a - 1) + K) ≤ n) (hun : u n ≤ η + δ) :
    ∀ j, a * (a - 1) ≤ j → j < a * (a - 1) + K →
      u (n - j) ≤ η + (δ + (a * (a - 1) + K : ℕ) * (ζ + tail p T * η)) / pmin ^ (a * (a - 1) + K) := by
  intro j hj1 hj2
  obtain ⟨x, y, hxy⟩ := frobenius_consecutive a j ha hj1
  obtain ⟨hsum, hlen⟩ := steps_of a x y
  set steps := List.replicate x a ++ List.replicate y (a + 1)
  have hst : ∀ s ∈ steps, s ≤ T ∧ pmin ≤ p s := by
    intro s hs
    simp [steps, List.mem_replicate] at hs
    rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨by omega, hpa⟩
    · exact ⟨haT, hpa1⟩
  have hη0 : 0 ≤ η := by linarith
  have hc : 0 ≤ ζ + tail p T * η := by have := tail_nonneg h T; positivity
  have hit := propagate_iter_low h hE hηζ hζ hpmin steps n δ hδ hst
    (by rw [hsum, ← hxy]; omega) hun
  rw [hsum, ← hxy, hlen] at hit
  have hxyj : x + y ≤ a * (a - 1) + K := by
    have : x + y ≤ j := by rw [hxy]; nlinarith
    omega
  have h1 := defi_le pmin _ hpmin hpmin1 hc (x + y) δ hδ
  have h2 := bound_mono pmin _ δ hpmin hpmin1 hc hδ hxyj
  push_cast at h1 h2 ⊢
  linarith

/-! ## Assemblage : le théorème de renouvellement -/

open Filter Topology

theorem tail_tendsto (h : Hyp p b u) : Tendsto (tail p) atTop (𝓝 0) := by
  have h1 := (h.psum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_sub 1
  rw [sub_self] at h1
  refine h1.congr (fun k => ?_)
  simp [tail, Function.comp_apply]

/-- **Majoration** : si u ≤ L + η à partir d'un rang et u ≥ L − δ infiniment souvent,
alors L · Σ_{k<K} r_k ≤ B. -/
theorem upper_core (h : Hyp p b u) {M L B : ℝ} {a : ℕ}
    (hM : ∀ m, u m ≤ M) (hB : ∀ n, ∑ j ∈ range (n + 1), b j ≤ B) (hL0 : 0 ≤ L)
    (hev : ∀ η > 0, ∀ᶠ m in atTop, u m ≤ L + η)
    (hfr : ∀ δ > 0, ∀ N, ∃ n ≥ N, L - δ ≤ u n)
    (hb0 : Tendsto b atTop (𝓝 0))
    (ha : 1 ≤ a) (hpa : 0 < p a) (hpa1 : 0 < p (a + 1)) (K : ℕ) :
    L * ∑ k ∈ range K, tail p k ≤ B := by
  obtain ⟨A, hA⟩ : ∃ A, a * (a - 1) = A := ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ k ∈ range K, tail p k := sum_nonneg (fun k _ => tail_nonneg h k)
  have hpmin0 : 0 < min (p a) (p (a + 1)) := lt_min hpa hpa1
  have hpmin1 : min (p a) (p (a + 1)) ≤ 1 :=
    le_trans (min_le_left _ _) (by simpa using partial_le_one' h {a})
  have hpW : 0 < min (p a) (p (a + 1)) ^ (A + K) := pow_pos hpmin0 _
  have hWr : (0:ℝ) ≤ ((A + K : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ ε > 0, (L - ε) * ∑ k ∈ range K, tail p k ≤ B := by
    intro ε hε
    obtain ⟨c, hc⟩ : ∃ c, c = ε * min (p a) (p (a + 1)) ^ (A + K) / 4 := ⟨_, rfl⟩
    have hc0 : 0 < c := by rw [hc]; positivity
    obtain ⟨c', hc'⟩ : ∃ c', c' = c / (((A + K : ℕ) : ℝ) + 1) := ⟨_, rfl⟩
    have hc'0 : 0 < c' := by rw [hc']; positivity
    have hWc' : ((A + K : ℕ) : ℝ) * c' ≤ c := by
      have : (((A + K : ℕ) : ℝ) + 1) * c' = c := by rw [hc']; field_simp
      nlinarith
    obtain ⟨T1, hT1⟩ := eventually_atTop.mp
      (((tail_tendsto h).const_mul M).eventually_lt_const (by rw [mul_zero]; exact hc'0))
    have hT : M * tail p (max T1 (a + 1)) < c' := hT1 _ (le_max_left _ _)
    have haT : a + 1 ≤ max T1 (a + 1) := le_max_right _ _
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp ((hev c' hc'0).and (hb0.eventually_lt_const hc'0))
    obtain ⟨n, hn, hun⟩ := hfr c hc0 (N0 + max T1 (a + 1) + (A + K) + K)
    have hwin := window_up h (K := K) (T := max T1 (a + 1)) hM (fun m hm => (hN0 m hm).1) hL0
      hc'0.le (fun m hm => (hN0 m hm).2.le) hpmin0 hpmin1 ha (min_le_left _ _) (min_le_right _ _)
      haT hc0.le (by rw [hA]; omega) hun
    rw [hA] at hwin
    have hnum : c + ((A + K : ℕ) : ℝ) * (c' + c' + M * tail p (max T1 (a + 1))) ≤
        ε * min (p a) (p (a + 1)) ^ (A + K) := by
      have h1 : ((A + K : ℕ) : ℝ) * (c' + c' + M * tail p (max T1 (a + 1))) ≤
          ((A + K : ℕ) : ℝ) * (3 * c') := mul_le_mul_of_nonneg_left (by linarith) hWr
      nlinarith
    have hX : (c + ((A + K : ℕ) : ℝ) * (c' + c' + M * tail p (max T1 (a + 1)))) /
        min (p a) (p (a + 1)) ^ (A + K) ≤ ε := by
      rw [div_le_iff₀ hpW]; exact hnum
    have hm : ∀ k ∈ range K, tail p k * (L - ε) ≤ tail p k * u (n - A - k) := by
      intro k hk
      rw [mem_range] at hk
      have h1 := hwin (A + k) (by omega) (by omega)
      have e : n - (A + k) = n - A - k := by omega
      rw [e] at h1
      exact mul_le_mul_of_nonneg_left (by linarith) (tail_nonneg h k)
    have hsub : ∑ k ∈ range K, tail p k * u (n - A - k) ≤
        ∑ k ∈ range (n - A + 1), tail p k * u (n - A - k) :=
      sum_le_sum_of_subset_of_nonneg (by intro k hk; rw [mem_range] at hk ⊢; omega)
        (fun k _ _ => mul_nonneg (tail_nonneg h k) (u_nonneg h _))
    rw [tail_identity h (n - A)] at hsub
    calc (L - ε) * ∑ k ∈ range K, tail p k = ∑ k ∈ range K, tail p k * (L - ε) := by
          rw [mul_sum]; exact sum_congr rfl (fun k _ => by ring)
      _ ≤ ∑ k ∈ range K, tail p k * u (n - A - k) := sum_le_sum hm
      _ ≤ _ := hsub
      _ ≤ B := hB _
  apply le_of_forall_pos_le_add
  intro e he
  have hk := key (e / (∑ k ∈ range K, tail p k + 1)) (by positivity)
  have h2 : e / (∑ k ∈ range K, tail p k + 1) * ∑ k ∈ range K, tail p k ≤ e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

/-- **Minoration** : si u ≥ ℓ − ζ à partir d'un rang et u ≤ ℓ + δ infiniment souvent,
alors B ≤ ℓ · μ, où μ = Σ r_k. -/
theorem lower_core (h : Hyp p b u) {M ℓ B μ : ℝ} {a : ℕ}
    (hM : ∀ m, u m ≤ M) (hBt : Tendsto (fun n => ∑ j ∈ range (n + 1), b j) atTop (𝓝 B))
    (hr : HasSum (tail p) μ) (hℓ0 : 0 ≤ ℓ)
    (hev : ∀ ζ > 0, ∀ᶠ m in atTop, ℓ - ζ ≤ u m)
    (hfr : ∀ δ > 0, ∀ N, ∃ n ≥ N, u n ≤ ℓ + δ)
    (ha : 1 ≤ a) (hpa : 0 < p a) (hpa1 : 0 < p (a + 1)) :
    B ≤ ℓ * μ := by
  obtain ⟨A, hA⟩ : ∃ A, a * (a - 1) = A := ⟨_, rfl⟩
  have hpmin0 : 0 < min (p a) (p (a + 1)) := lt_min hpa hpa1
  have hpmin1 : min (p a) (p (a + 1)) ≤ 1 :=
    le_trans (min_le_left _ _) (by simpa using partial_le_one' h {a})
  have hM0 : 0 ≤ M := le_trans (u_nonneg h 0) (hM 0)
  have hμS : ∀ K, ∑ k ∈ range K, tail p k ≤ μ :=
    fun K => sum_le_hasSum _ (fun k _ => tail_nonneg h k) hr
  have hμ0 : 0 ≤ μ := le_trans (by simp) (hμS 0)
  apply le_of_forall_pos_le_add
  intro e he
  have hSt : Tendsto (fun K => M * (μ - ∑ k ∈ range K, tail p k)) atTop (𝓝 (M * (μ - μ))) :=
    (hr.tendsto_sum_nat.const_sub μ).const_mul M
  rw [sub_self, mul_zero] at hSt
  obtain ⟨K, hK⟩ := (hSt.eventually_lt_const (by positivity : (0:ℝ) < e / 3)).exists
  have hK' : M * (μ - ∑ k ∈ range K, tail p k) < e / 3 := hK
  obtain ⟨ε, hε⟩ : ∃ ε, ε = e / (3 * (μ + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεμ : ε * μ ≤ e / 3 := by
    have : ε * (3 * (μ + 1)) = e := by rw [hε]; field_simp
    nlinarith
  have hpW : 0 < min (p a) (p (a + 1)) ^ (A + K) := pow_pos hpmin0 _
  have hWr : (0:ℝ) ≤ ((A + K : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ : ∃ c, c = ε * min (p a) (p (a + 1)) ^ (A + K) / 3 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨c', hc'⟩ : ∃ c', c' = c / (((A + K : ℕ) : ℝ) + 1) := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; positivity
  have hWc' : ((A + K : ℕ) : ℝ) * c' ≤ c := by
    have : (((A + K : ℕ) : ℝ) + 1) * c' = c := by rw [hc']; field_simp
    nlinarith
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp
    (((tail_tendsto h).mul_const ℓ).eventually_lt_const (by rw [zero_mul]; exact hc'0))
  have hT : tail p (max T1 (a + 1)) * ℓ < c' := hT1 _ (le_max_left _ _)
  have haT : a + 1 ≤ max T1 (a + 1) := le_max_right _ _
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    ((hev c' hc'0).and (hBt.eventually_const_lt (by linarith : B - e / 3 < B)))
  obtain ⟨n, hn, hun⟩ := hfr c hc0 (N0 + max T1 (a + 1) + (A + K) + K + A)
  have hE : ∀ m, N0 ≤ m → ℓ - min c' ℓ ≤ u m := by
    intro m hm
    rcases le_total c' ℓ with hle | hle
    · rw [min_eq_left hle]; exact (hN0 m hm).1
    · rw [min_eq_right hle, sub_self]; exact u_nonneg h m
  have hwin := window_low h (K := K) (T := max T1 (a + 1)) hE (sub_nonneg.mpr (min_le_right _ _))
    (le_min hc'0.le hℓ0) hpmin0 hpmin1 ha (min_le_left _ _) (min_le_right _ _) haT hc0.le
    (by rw [hA]; omega) hun
  rw [hA] at hwin
  have hnum : c + ((A + K : ℕ) : ℝ) * (min c' ℓ + tail p (max T1 (a + 1)) * ℓ) ≤
      ε * min (p a) (p (a + 1)) ^ (A + K) := by
    have h1 : ((A + K : ℕ) : ℝ) * (min c' ℓ + tail p (max T1 (a + 1)) * ℓ) ≤
        ((A + K : ℕ) : ℝ) * (2 * c') :=
      mul_le_mul_of_nonneg_left (by linarith [min_le_left c' ℓ]) hWr
    nlinarith
  have hX : (c + ((A + K : ℕ) : ℝ) * (min c' ℓ + tail p (max T1 (a + 1)) * ℓ)) /
      min (p a) (p (a + 1)) ^ (A + K) ≤ ε := by
    rw [div_le_iff₀ hpW]; exact hnum
  obtain ⟨m, hm_def⟩ : ∃ m, m = n - A := ⟨_, rfl⟩
  have hmN : N0 ≤ m := by omega
  have hKm : K ≤ m + 1 := by omega
  have hid := tail_identity h m
  rw [← sum_range_add_sum_Ico (fun k => tail p k * u (m - k)) hKm] at hid
  have hpart1 : ∑ k ∈ range K, tail p k * u (m - k) ≤ (ℓ + ε) * ∑ k ∈ range K, tail p k := by
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    rw [mem_range] at hk
    have h1 := hwin (A + k) (by omega) (by omega)
    have e' : n - (A + k) = m - k := by omega
    rw [e'] at h1
    rw [mul_comm (ℓ + ε)]
    exact mul_le_mul_of_nonneg_left (by linarith) (tail_nonneg h k)
  have hpart2 : ∑ k ∈ Ico K (m + 1), tail p k * u (m - k) ≤
      M * (μ - ∑ k ∈ range K, tail p k) := by
    have h1 : ∑ k ∈ Ico K (m + 1), tail p k * u (m - k) ≤ ∑ k ∈ Ico K (m + 1), tail p k * M :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hM _) (tail_nonneg h k))
    have h2 : ∑ k ∈ range K, tail p k + ∑ k ∈ Ico K (m + 1), tail p k ≤ μ := by
      rw [sum_range_add_sum_Ico _ hKm]; exact hμS _
    rw [← sum_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left
      (by linarith : ∑ k ∈ Ico K (m + 1), tail p k ≤ μ - ∑ k ∈ range K, tail p k) hM0]
  have hBm : B - e / 3 < ∑ j ∈ range (m + 1), b j := (hN0 m hmN).2
  have hprod := mul_le_mul_of_nonneg_left (hμS K) (by linarith : 0 ≤ ℓ + ε)
  nlinarith

/-- **Théorème de renouvellement discret** (Erdős–Feller–Pollard), sous la forme :
p ≥ 0, p 0 = 0, Σ p = 1, deux entiers consécutifs a, a + 1 dans le support de p (apériodicité),
moyenne finie (Σ r_k < ∞), b ≥ 0 sommable. Alors u n → (Σ b) / (Σ r_k). -/
theorem renewal (h : Hyp p b u) (hb : Summable b) (hr : Summable (tail p))
    {a : ℕ} (ha : 1 ≤ a) (hpa : 0 < p a) (hpa1 : 0 < p (a + 1)) :
    Tendsto u atTop (𝓝 ((∑' n, b n) / ∑' k, tail p k)) := by
  set B := ∑' n, b n with hBdef
  set μ := ∑' k, tail p k with hμdef
  have hBn : ∀ n, ∑ j ∈ range (n + 1), b j ≤ B :=
    fun n => sum_le_hasSum (range (n + 1)) (fun i _ => h.bnn i) hb.hasSum
  have hM : ∀ m, u m ≤ B := fun m => (u_le h m).trans (hBn m)
  have hμ1 : 1 ≤ μ := by
    have := sum_le_hasSum (range 1) (fun i _ => tail_nonneg h i) hr.hasSum
    simpa [tail_zero h] using this
  have hbdd : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨B, hM⟩
  have hbdd' : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, u_nonneg h⟩
  have hco : IsCoboundedUnder (· ≤ ·) atTop u := hbdd'.isCoboundedUnder_le
  have hco' : IsCoboundedUnder (· ≥ ·) atTop u := hbdd.isCoboundedUnder_ge
  have hℓ0 : 0 ≤ liminf u atTop := le_liminf_of_le hco' (Eventually.of_forall (u_nonneg h))
  have hℓL : liminf u atTop ≤ limsup u atTop := liminf_le_limsup hbdd hbdd'
  have hup : limsup u atTop * μ ≤ B :=
    le_of_tendsto' (hr.hasSum.tendsto_sum_nat.const_mul (limsup u atTop)) (fun K =>
      upper_core h hM hBn (hℓ0.trans hℓL)
        (fun η hη => (eventually_lt_of_limsup_lt (by linarith : limsup u atTop < limsup u atTop + η)
          hbdd).mono (fun m hm => hm.le))
        (fun δ hδ N => by
          obtain ⟨n, hn, h'⟩ := (frequently_atTop.mp (frequently_lt_of_lt_limsup hco
            (by linarith : limsup u atTop - δ < limsup u atTop))) N
          exact ⟨n, hn, h'.le⟩)
        hb.tendsto_atTop_zero ha hpa hpa1 K)
  have hlow : B ≤ liminf u atTop * μ :=
    lower_core h hM (hb.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hr.hasSum hℓ0
      (fun ζ hζ => (eventually_lt_of_lt_liminf (by linarith : liminf u atTop - ζ < liminf u atTop)
        hbdd').mono (fun m hm => hm.le))
      (fun δ hδ N => by
        obtain ⟨n, hn, h'⟩ := (frequently_atTop.mp (frequently_lt_of_liminf_lt hco'
          (by linarith : liminf u atTop < liminf u atTop + δ))) N
        exact ⟨n, hn, h'.le⟩)
      ha hpa hpa1
  have hμ0 : 0 < μ := by linarith
  have hprod := mul_le_mul_of_nonneg_right hℓL hμ0.le
  have hLeq : limsup u atTop = B / μ := by
    rw [eq_div_iff hμ0.ne']; linarith
  have hℓeq : liminf u atTop = B / μ := by
    rw [eq_div_iff hμ0.ne']; linarith
  exact tendsto_of_liminf_eq_limsup hℓeq hLeq hbdd hbdd'

end Renewal


-- ===== Assembly.lean =====

/-!
# A289176, étape R1.H1 : assemblage analytique (sans combinatoire)

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Référence : `notes/assemblage_H1.md`, § 3 à 5.

* `conv_null` : convolution d'une suite sommable positive par une suite bornée qui tend vers 0.
* `conv_eq_of_renewal` : la solution d'une équation de renouvellement est la convolution du
  terme de bord par la suite de renouvellement U.
* `uniform_conv` (**Lemme U**) : si U → L et 0 ≤ β_w(i) ≤ C rⁱ (r < 1), alors
  Σ_{i ≤ j} β_w(i) U(j − i) → L · Σ β_w uniformément en w.
-/

namespace Assembly

open Finset Filter Topology

/-- Convolution d'une suite sommable positive par une suite bornée qui tend vers 0. -/
theorem conv_null (a e : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha : Summable a) (M : ℝ)
    (heM : ∀ n, |e n| ≤ M) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun j => ∑ i ∈ range (j + 1), a i * |e (j - i)|) atTop (𝓝 0) := by
  set F : ℕ → ℕ → ℝ := fun j i => if i ≤ j then a i * |e (j - i)| else 0 with hF
  have hsum : ∀ j, ∑ i ∈ range (j + 1), a i * |e (j - i)| = ∑' i, F j i := by
    intro j
    rw [tsum_eq_sum (s := range (j + 1))]
    · apply sum_congr rfl
      intro i hi
      simp only [hF, mem_range] at hi ⊢
      rw [if_pos (by omega)]
    · intro i hi
      simp only [hF, mem_range] at hi ⊢
      rw [if_neg (by omega)]
  simp_rw [hsum]
  have h0 : (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_tsum_of_dominated_convergence (bound := fun i => a i * M)
    (ha.mul_right M) ?_ ?_
  · intro i
    have hshift : Tendsto (fun j => e (j - i)) atTop (𝓝 0) :=
      he.comp (tendsto_sub_atTop_nat i)
    have habs : Tendsto (fun j => a i * |e (j - i)|) atTop (𝓝 0) := by
      have := (hshift.abs).const_mul (a i)
      simpa using this
    refine habs.congr' ?_
    filter_upwards [eventually_ge_atTop i] with j hj
    simp [hF, hj]
  · refine Eventually.of_forall (fun j i => ?_)
    simp only [hF]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 i), abs_abs]
      exact mul_le_mul_of_nonneg_left (heM _) (ha0 i)
    · simp only [norm_zero]
      have hM : 0 ≤ M := (abs_nonneg _).trans (heM 0)
      exact mul_nonneg (ha0 i) hM

/-- Majoration de la queue d'une suite dominée par une suite géométrique. -/
theorem tail_le_geom (f : ℕ → ℝ) (C r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ C * r ^ i) (k : ℕ) :
    ∑' i, f (i + k) ≤ C * r ^ k / (1 - r) := by
  have hg : Summable (fun i : ℕ => C * r ^ k * r ^ i) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hle : ∀ i, f (i + k) ≤ C * r ^ k * r ^ i := by
    intro i
    calc f (i + k) ≤ C * r ^ (i + k) := hf _
      _ = C * r ^ k * r ^ i := by ring
  calc ∑' i, f (i + k) ≤ ∑' i : ℕ, C * r ^ k * r ^ i :=
        Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun i => hf0 _) hle hg) hg
    _ = C * r ^ k / (1 - r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- **Lemme U** : convergence uniforme des convolutions. -/
theorem uniform_conv {ι : Type*} (U : ℕ → ℝ) (L M : ℝ) (hU : Tendsto U atTop (𝓝 L))
    (hUM : ∀ n, |U n - L| ≤ M) (β : ι → ℕ → ℝ) (C r : ℝ) (hC : 0 ≤ C) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hβ0 : ∀ w i, 0 ≤ β w i) (hβ : ∀ w i, β w i ≤ C * r ^ i) :
    ∀ ε > 0, ∃ J, ∀ j ≥ J, ∀ w,
      |∑ i ∈ range (j + 1), β w i * U (j - i) - L * ∑' i, β w i| ≤ ε := by
  have hgeom : Summable (fun i : ℕ => C * r ^ i) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hsumβ : ∀ w, Summable (β w) := fun w =>
    Summable.of_nonneg_of_le (hβ0 w) (hβ w) hgeom
  -- borne uniforme indépendante de w
  set g : ℕ → ℝ := fun j => ∑ i ∈ range (j + 1), C * r ^ i * |U (j - i) - L| +
    |L| * (C * r ^ (j + 1) / (1 - r)) with hg
  have hbound : ∀ j w,
      |∑ i ∈ range (j + 1), β w i * U (j - i) - L * ∑' i, β w i| ≤ g j := by
    intro j w
    have hsplit := (hsumβ w).sum_add_tsum_nat_add (j + 1)
    have heq : ∑ i ∈ range (j + 1), β w i * U (j - i) - L * ∑' i, β w i =
        ∑ i ∈ range (j + 1), β w i * (U (j - i) - L) - L * ∑' i, β w (i + (j + 1)) := by
      rw [← hsplit, mul_add, mul_sum]
      simp only [mul_sub, sum_sub_distrib]
      ring_nf
    rw [heq]
    have htail0 : 0 ≤ ∑' i, β w (i + (j + 1)) := tsum_nonneg (fun i => hβ0 w _)
    have htail := tail_le_geom (β w) C r hr0 hr1 (hβ0 w) (hβ w) (j + 1)
    calc |∑ i ∈ range (j + 1), β w i * (U (j - i) - L) - L * ∑' i, β w (i + (j + 1))|
        ≤ |∑ i ∈ range (j + 1), β w i * (U (j - i) - L)| +
            |L * ∑' i, β w (i + (j + 1))| := abs_sub _ _
      _ ≤ ∑ i ∈ range (j + 1), C * r ^ i * |U (j - i) - L| +
            |L| * (C * r ^ (j + 1) / (1 - r)) := by
          gcongr with i hi
          · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
            rw [abs_mul, abs_of_nonneg (hβ0 w i)]
            exact mul_le_mul_of_nonneg_right (hβ w i) (abs_nonneg _)
          · rw [abs_mul, abs_of_nonneg htail0]
            exact mul_le_mul_of_nonneg_left htail (abs_nonneg _)
  -- g j → 0
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ∑ i ∈ range (j + 1), C * r ^ i * |U (j - i) - L|)
        atTop (𝓝 0) := by
      have := conv_null (fun i => C * r ^ i) (fun n => U n - L)
        (fun i => mul_nonneg hC (pow_nonneg hr0 i)) hgeom M hUM
        (by simpa using hU.sub_const L)
      simpa using this
    have h2 : Tendsto (fun j : ℕ => |L| * (C * r ^ (j + 1) / (1 - r))) atTop (𝓝 0) := by
      have hp : Tendsto (fun j : ℕ => r ^ (j + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
      have := ((hp.const_mul C).div_const (1 - r)).const_mul |L|
      simpa using this
    simpa [hg] using h1.add h2
  intro ε hε
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hg0) ε hε
  refine ⟨J, fun j hj w => (hbound j w).trans ?_⟩
  have := hJ j hj
  rw [Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans this.le

/-- Version uniforme de `conv_null` : famille E_w bornée par M, tendant vers 0 uniformément. -/
theorem uniform_conv_null {ι : Type*} (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha : Summable a)
    (E : ι → ℕ → ℝ) (M : ℝ) (hEM : ∀ w n, |E w n| ≤ M)
    (hE : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ w, |E w n| ≤ ε) :
    ∀ ε > 0, ∃ J, ∀ j ≥ J, ∀ w, ∑ i ∈ range (j + 1), a i * |E w (j - i)| ≤ ε := by
  intro ε hε
  set A := ∑' i, a i with hA
  have hA0 : 0 ≤ A := tsum_nonneg ha0
  have hM0 : 0 ≤ M ∨ IsEmpty ι := by
    by_cases h : Nonempty ι
    · obtain ⟨w⟩ := h; exact Or.inl ((abs_nonneg _).trans (hEM w 0))
    · exact Or.inr (not_nonempty_iff.mp h)
  -- queue de a
  have htail : Tendsto (fun I => ∑' i, a (i + I)) atTop (𝓝 0) := tendsto_sum_nat_add a
  have hMp : 0 < |M| + 1 := by positivity
  obtain ⟨I, hI⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2 / (|M| + 1)) (by positivity)
  obtain ⟨N, hN⟩ := hE (ε / 2 / (A + 1)) (by positivity)
  refine ⟨I + N, fun j hj w => ?_⟩
  have hIt := hI I le_rfl
  rw [Real.dist_eq, sub_zero] at hIt
  have hIt' : ∑' i, a (i + I) ≤ ε / 2 / (|M| + 1) := (le_abs_self _).trans hIt.le
  rw [← sum_range_add_sum_Ico _ (show I ≤ j + 1 by omega)]
  have h1 : ∑ i ∈ range I, a i * |E w (j - i)| ≤ ε / 2 := by
    calc ∑ i ∈ range I, a i * |E w (j - i)| ≤ ∑ i ∈ range I, a i * (ε / 2 / (A + 1)) := by
          apply sum_le_sum; intro i hi; simp at hi
          exact mul_le_mul_of_nonneg_left (hN _ (by omega) w) (ha0 i)
      _ = (∑ i ∈ range I, a i) * (ε / 2 / (A + 1)) := by rw [sum_mul]
      _ ≤ A * (ε / 2 / (A + 1)) := by
          gcongr; exact Summable.sum_le_tsum _ (fun i _ => ha0 i) ha
      _ ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have h2 : ∑ i ∈ Ico I (j + 1), a i * |E w (j - i)| ≤ ε / 2 := by
    calc ∑ i ∈ Ico I (j + 1), a i * |E w (j - i)| ≤ ∑ i ∈ Ico I (j + 1), a i * (|M| + 1) := by
          apply sum_le_sum; intro i _
          refine mul_le_mul_of_nonneg_left ?_ (ha0 i)
          exact (hEM w _).trans ((le_abs_self M).trans (by linarith))
      _ = (∑ k ∈ range (j + 1 - I), a (I + k)) * (|M| + 1) := by
          rw [← sum_mul, sum_Ico_eq_sum_range]
      _ ≤ (∑' k, a (k + I)) * (|M| + 1) := by
          gcongr
          simp_rw [add_comm I]
          exact Summable.sum_le_tsum _ (fun i _ => ha0 _) ((summable_nat_add_iff I).mpr ha)
      _ ≤ ε / 2 / (|M| + 1) * (|M| + 1) := by gcongr
      _ = ε / 2 := by field_simp
  linarith

/-- **Poids** : si u_w → c_w uniformément et |u_w| ≤ B, et ℓ ≥ 0 sommable, alors
Σ_{i ≤ j} u_w(i) ℓ(j − i) → c_w Σ ℓ uniformément en w. -/
theorem uniform_weight {ι : Type*} (u : ι → ℕ → ℝ) (c : ι → ℝ) (B : ℝ)
    (huB : ∀ w n, |u w n| ≤ B) (hcB : ∀ w, |c w| ≤ B)
    (hu : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ w, |u w n - c w| ≤ ε)
    (ℓ : ℕ → ℝ) (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ : Summable ℓ) :
    ∀ ε > 0, ∃ J, ∀ j ≥ J, ∀ w,
      |∑ i ∈ range (j + 1), u w i * ℓ (j - i) - c w * ∑' n, ℓ n| ≤ ε := by
  intro ε hε
  have hconv := uniform_conv_null ℓ hℓ0 hℓ (fun w n => u w n - c w) (2 * B)
    (fun w n => (abs_sub _ _).trans (by linarith [huB w n, hcB w])) hu (ε / 2) (by positivity)
  obtain ⟨J1, hJ1⟩ := hconv
  have htail : Tendsto (fun k => ∑' n, ℓ (n + k)) atTop (𝓝 0) := tendsto_sum_nat_add ℓ
  have hBp : 0 < |B| + 1 := by positivity
  obtain ⟨J2, hJ2⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2 / (|B| + 1)) (by positivity)
  refine ⟨J1 + J2, fun j hj w => ?_⟩
  -- réindexation : Σ_{i ≤ j} u i ℓ (j − i) = Σ_{n ≤ j} ℓ n u (j − n)
  have hre : ∑ i ∈ range (j + 1), u w i * ℓ (j - i) =
      ∑ n ∈ range (j + 1), ℓ n * u w (j - n) := by
    rw [← sum_range_reflect]
    apply sum_congr rfl; intro n hn; simp at hn
    rw [mul_comm]; congr 2 <;> omega
  have hsplit := hℓ.sum_add_tsum_nat_add (j + 1)
  have heq : ∑ i ∈ range (j + 1), u w i * ℓ (j - i) - c w * ∑' n, ℓ n =
      ∑ n ∈ range (j + 1), ℓ n * (u w (j - n) - c w) - c w * ∑' n, ℓ (n + (j + 1)) := by
    rw [hre, ← hsplit, mul_add, mul_sum]
    simp only [mul_sub, sum_sub_distrib]
    ring_nf
  rw [heq]
  have hA := hJ1 j (by omega) w
  have hT := hJ2 (j + 1) (by omega)
  rw [Real.dist_eq, sub_zero] at hT
  have hT0 : 0 ≤ ∑' n, ℓ (n + (j + 1)) := tsum_nonneg (fun n => hℓ0 _)
  rw [abs_of_nonneg hT0] at hT
  calc |∑ n ∈ range (j + 1), ℓ n * (u w (j - n) - c w) - c w * ∑' n, ℓ (n + (j + 1))|
      ≤ ∑ n ∈ range (j + 1), ℓ n * |u w (j - n) - c w| + |c w| * ∑' n, ℓ (n + (j + 1)) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          apply sum_congr rfl; intro n _; rw [abs_mul, abs_of_nonneg (hℓ0 n)]
        · rw [abs_mul, abs_of_nonneg hT0]
    _ ≤ ε / 2 + (|B| + 1) * (ε / 2 / (|B| + 1)) := by
        exact add_le_add hA (mul_le_mul ((hcB w).trans ((le_abs_self B).trans (by linarith)))
          hT.le hT0 (by positivity))
    _ = ε := by field_simp; ring

/-! ## § 4. Décomposition d'un préfixe (arithmétique des intervalles d'indices)

`c m` est le nombre d'enfants des m premières unités de x (K1) : c 0 = 0,
m < c(m+1) − c(m) + c(m) avec 1 ≤ c(m+1) − c(m) ≤ 3. Les descendants de profondeur j de
l'unité ν occupent l'intervalle d'indices [c^[j] ν, c^[j] (ν+1)). -/

section Prefix

variable (c : ℕ → ℕ)

/-- Contribution des descendants de profondeur j de l'unité ν. -/
def piece (e : ℕ → ℝ) (j ν : ℕ) : ℝ := ∑ i ∈ Ico (c^[j] ν) (c^[j] (ν + 1)), e i

theorem sum_pieces (hc0 : c 0 = 0) (hmono : Monotone c) (e : ℕ → ℝ) (j N : ℕ) :
    ∑ ν ∈ range N, piece c e j ν = ∑ i ∈ range (c^[j] N), e i := by
  have hm : Monotone (c^[j]) := hmono.iterate j
  have h0 : c^[j] 0 = 0 := Function.iterate_fixed hc0 j
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [sum_range_succ, ih, piece, sum_range_add_sum_Ico _ (hm (Nat.le_succ N))]

theorem prefix_bound (hc0 : c 0 = 0) (hmono : StrictMono c) (hstep : ∀ m, c (m + 1) ≤ c m + 3)
    (e : ℕ → ℝ) (T : ℕ) (δ : ℕ → ℝ) (hδ0 : ∀ j, 0 ≤ δ j)
    (hδ : ∀ j ν, c^[j] (ν + 1) ≤ T → |piece c e j ν| ≤ δ j) :
    ∀ k M j, M < c^[k] 1 → c^[j] M ≤ T →
      |∑ ν ∈ range M, piece c e j ν| ≤ 2 * ∑ l ∈ range k, δ (j + l) := by
  have hmono' : Monotone c := hmono.monotone
  have hge : ∀ m, m ≤ c m := fun m => hmono.le_apply
  intro k
  induction k with
  | zero =>
    intro M j hM _
    simp at hM; subst hM; simp
  | succ k ih =>
    intro M j hM hT
    set M' := Nat.findGreatest (fun m => c m ≤ M) M with hM'
    have hcM' : c M' ≤ M := by
      have := Nat.findGreatest_spec (P := fun m => c m ≤ M) (m := 0) (Nat.zero_le M)
        (by simp [hc0])
      simpa [hM'] using this
    have hM'le : M' ≤ M := Nat.findGreatest_le M
    have hlt : M < c (M' + 1) := by
      by_contra hcon
      push Not at hcon
      by_cases h : M' + 1 ≤ M
      · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self M') h hcon
      · have : M' = M := by omega
        have := hge (M' + 1); omega
    have hextra : M - c M' ≤ 2 := by have := hstep M'; omega
    have hM'k : M' < c^[k] 1 := by
      by_contra hcon
      push Not at hcon
      have h1 : c^[k + 1] 1 ≤ c M' := by
        rw [Function.iterate_succ_apply']; exact hmono' hcon
      omega
    have hmj : Monotone (c^[j]) := hmono'.iterate j
    -- découpage
    rw [← sum_range_add_sum_Ico _ hcM']
    have hfirst : ∑ ν ∈ range (c M'), piece c e j ν = ∑ ν ∈ range M', piece c e (j + 1) ν := by
      rw [sum_pieces c hc0 hmono', sum_pieces c hc0 hmono', Function.iterate_succ_apply]
    rw [hfirst]
    have hT' : c^[j + 1] M' ≤ T := by
      rw [Function.iterate_succ_apply]; exact (hmj hcM').trans hT
    have hrec := ih M' (j + 1) hM'k hT'
    have hsecond : |∑ ν ∈ Ico (c M') M, piece c e j ν| ≤ 2 * δ j := by
      calc |∑ ν ∈ Ico (c M') M, piece c e j ν| ≤ ∑ ν ∈ Ico (c M') M, |piece c e j ν| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ ν ∈ Ico (c M') M, δ j := by
            apply sum_le_sum; intro ν hν; simp at hν
            exact hδ j ν ((hmj (by omega : ν + 1 ≤ M)).trans hT)
        _ = ((M - c M' : ℕ) : ℝ) * δ j := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ 2 * δ j := mul_le_mul_of_nonneg_right (by exact_mod_cast hextra) (hδ0 j)
    calc |∑ ν ∈ range M', piece c e (j + 1) ν + ∑ ν ∈ Ico (c M') M, piece c e j ν|
        ≤ |∑ ν ∈ range M', piece c e (j + 1) ν| + |∑ ν ∈ Ico (c M') M, piece c e j ν| :=
          abs_add_le _ _
      _ ≤ 2 * ∑ l ∈ range k, δ (j + 1 + l) + 2 * δ j := add_le_add hrec hsecond
      _ = 2 * ∑ l ∈ range (k + 1), δ (j + l) := by
          rw [sum_range_succ', add_zero]
          simp only [add_assoc, add_comm 1]
          ring_nf

theorem iterate_one_ge (hgrow : ∀ m, 1 ≤ m → m + 1 ≤ c m) : ∀ k, k + 1 ≤ c^[k] 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := hgrow (c^[k] 1) (by omega); omega

/-- **§ 5 (abstrait)** : contrôle des pièces et minoration des générations ⇒ erreur relative
négligeable sur les préfixes d'unités. -/
theorem prefix_density (hc0 : c 0 = 0) (hmono : StrictMono c)
    (hstep : ∀ m, c (m + 1) ≤ c m + 3) (hgrow : ∀ m, 1 ≤ m → m + 1 ≤ c m)
    (e len : ℕ → ℝ) (hlen0 : ∀ i, 0 ≤ len i) (z θ C a : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (hθ0 : 0 ≤ θ)
    (hθz : θ * z < 1) (hC : 0 ≤ C) (ha : 0 < a) (ε : ℕ → ℝ) (hε0 : ∀ j, 0 ≤ ε j)
    (hε : Tendsto ε atTop (𝓝 0))
    (hpiece : ∀ k j ν, c^[j] (ν + 1) < c^[k] 1 →
      |piece c e j ν| ≤ ε j / z ^ j + C * ((k : ℝ) + 1) ^ 2 * θ ^ j)
    (hlow : ∀ k, a / z ^ k ≤ ∑ i ∈ range (c^[k] 1), len i) :
    ∀ η > 0, ∃ M0, ∀ M ≥ M0, |∑ i ∈ range M, e i| ≤ η * ∑ i ∈ range M, len i := by
  set θ' := max θ 1 with hθ'
  have hθ'1 : 1 ≤ θ' := le_max_right _ _
  have hθ'z : θ' * z < 1 := by
    rcases le_total θ 1 with h | h
    · have : θ' = 1 := max_eq_right h
      rw [this]; linarith
    · have : θ' = θ := max_eq_left h
      rw [this]; exact hθz
  have hr0 : 0 < θ' * z := by positivity
  -- suite majorante
  obtain ⟨Bε, hBε⟩ := hε.bddAbove_range
  have hεB : ∀ n, |ε n| ≤ Bε := fun n => by
    rw [abs_of_nonneg (hε0 n)]; exact hBε ⟨n, rfl⟩
  set B : ℕ → ℝ := fun k => 2 * (∑ i ∈ range (k + 1), z ^ i * |ε (k - i)| +
    C * ((k : ℝ) + 2) ^ 3 * (θ' * z) ^ k) with hB
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have h1 := conv_null (fun i => z ^ i) ε (fun i => by positivity)
      (summable_geometric_of_lt_one hz0.le hz1) Bε hεB hε
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 2) ^ 3 * (θ' * z) ^ k) atTop (𝓝 0) := by
      have h := tendsto_pow_const_mul_const_pow_of_lt_one 3 hr0.le hθ'z
      have h' := ((tendsto_add_atTop_iff_nat 2).mpr h).const_mul ((θ' * z) ^ 2)⁻¹
      refine (h'.congr fun k => ?_).trans (by simp)
      push_cast
      rw [pow_add]; field_simp
    have := (h1.add (h2.const_mul C)).const_mul 2
    simpa [hB, mul_assoc] using this
  -- inégalité principale
  have hmain : ∀ k M, c^[k] 1 ≤ M → M < c^[k + 1] 1 →
      |∑ i ∈ range M, e i| ≤ B k / a * ∑ i ∈ range M, len i := by
    intro k M hkM hMk
    set δ : ℕ → ℝ := fun l => ε l / z ^ l + C * ((k : ℝ) + 2) ^ 2 * θ ^ l with hδ
    have hδ0 : ∀ l, 0 ≤ δ l := fun l =>
      add_nonneg (div_nonneg (hε0 l) (by positivity))
        (mul_nonneg (mul_nonneg hC (by positivity)) (pow_nonneg hθ0 l))
    have hpb := prefix_bound c hc0 hmono (fun m => hstep m) e M δ hδ0
      (fun j ν hν => by
        have := hpiece (k + 1) j ν (lt_of_le_of_lt hν hMk)
        simpa [hδ, add_assoc, one_add_one_eq_two] using this)
      (k + 1) M 0 hMk (by simp)
    rw [sum_pieces c hc0 hmono.monotone] at hpb
    simp only [Function.iterate_zero, id, zero_add] at hpb
    -- z^k · Σ δ ≤ B k / 2
    have hzk : 0 < z ^ k := by positivity
    have hsumδ : z ^ k * (2 * ∑ l ∈ range (k + 1), δ l) ≤ B k := by
      have hA : z ^ k * ∑ l ∈ range (k + 1), ε l / z ^ l ≤
          ∑ i ∈ range (k + 1), z ^ i * |ε (k - i)| := by
        rw [mul_sum, ← sum_range_reflect]
        apply sum_le_sum; intro i hi; simp at hi
        have hkl : k - (k + 1 - 1 - i) = i := by omega
        have hl : k + 1 - 1 - i = k - i := by omega
        rw [hl, abs_of_nonneg (hε0 _)]
        have : z ^ k = z ^ i * z ^ (k - i) := by rw [← pow_add]; congr 1; omega
        rw [this]; field_simp; rfl
      have hT : z ^ k * ∑ l ∈ range (k + 1), C * ((k : ℝ) + 2) ^ 2 * θ ^ l ≤
          C * ((k : ℝ) + 2) ^ 3 * (θ' * z) ^ k := by
        rw [← mul_sum]
        have hθl : ∀ l ∈ range (k + 1), θ ^ l ≤ θ' ^ k := by
          intro l hl; simp at hl
          calc θ ^ l ≤ θ' ^ l := pow_le_pow_left₀ hθ0 (le_max_left _ _) l
            _ ≤ θ' ^ k := pow_le_pow_right₀ hθ'1 (by omega)
        have hs : ∑ l ∈ range (k + 1), θ ^ l ≤ ((k : ℝ) + 2) * θ' ^ k := by
          calc ∑ l ∈ range (k + 1), θ ^ l ≤ ∑ l ∈ range (k + 1), θ' ^ k := sum_le_sum hθl
            _ = ((k : ℝ) + 1) * θ' ^ k := by simp
            _ ≤ ((k : ℝ) + 2) * θ' ^ k := by gcongr; linarith
        calc z ^ k * (C * ((k : ℝ) + 2) ^ 2 * ∑ l ∈ range (k + 1), θ ^ l)
            ≤ z ^ k * (C * ((k : ℝ) + 2) ^ 2 * (((k : ℝ) + 2) * θ' ^ k)) := by gcongr
          _ = C * ((k : ℝ) + 2) ^ 3 * (θ' * z) ^ k := by rw [mul_pow]; ring
      have hsplit : ∑ l ∈ range (k + 1), δ l = ∑ l ∈ range (k + 1), ε l / z ^ l +
          ∑ l ∈ range (k + 1), C * ((k : ℝ) + 2) ^ 2 * θ ^ l := by
        rw [← sum_add_distrib]
      rw [hsplit, hB]
      nlinarith [hA, hT]
    have hlen := hlow k
    have hlenM : ∑ i ∈ range (c^[k] 1), len i ≤ ∑ i ∈ range M, len i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hkM) (fun i _ _ => hlen0 i)
    have hBk0 : 0 ≤ B k :=
      mul_nonneg zero_le_two (add_nonneg (sum_nonneg fun i _ => by positivity)
        (mul_nonneg (mul_nonneg hC (by positivity)) (by positivity)))
    have h1 : 2 * ∑ l ∈ range (k + 1), δ l ≤ B k / z ^ k := by
      rw [le_div_iff₀ hzk]; linarith
    calc |∑ i ∈ range M, e i| ≤ 2 * ∑ l ∈ range (k + 1), δ l := hpb
      _ ≤ B k / z ^ k := h1
      _ = B k / a * (a / z ^ k) := by field_simp
      _ ≤ B k / a * ∑ i ∈ range M, len i := by
          gcongr; exact hlen.trans hlenM
  intro η hη
  obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.mp hB0) (η * a) (by positivity)
  refine ⟨c^[K0] 1, fun M hM => ?_⟩
  have hge := iterate_one_ge c hgrow
  set k := Nat.findGreatest (fun k => c^[k] 1 ≤ M) M with hk
  have hK0M : K0 ≤ M := by have := hge K0; omega
  have hKk : K0 ≤ k := Nat.le_findGreatest hK0M hM
  have hkM : c^[k] 1 ≤ M := by
    have := Nat.findGreatest_spec (P := fun k => c^[k] 1 ≤ M) hK0M hM
    simpa [hk] using this
  have hMk : M < c^[k + 1] 1 := by
    by_contra hcon
    push Not at hcon
    by_cases h : k + 1 ≤ M
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h hcon
    · have := hge (k + 1); omega
  have hBk := hK0 k hKk
  rw [Real.dist_eq, sub_zero] at hBk
  have hBle : B k / a ≤ η := by
    rw [div_le_iff₀ ha]; exact (le_abs_self _).trans hBk.le
  have hsum0 : 0 ≤ ∑ i ∈ range M, len i := sum_nonneg fun i _ => hlen0 i
  exact (hmain k M hkM hMk).trans (mul_le_mul_of_nonneg_right hBle hsum0)

end Prefix

/-! ## § 0. De la densité des 1 aux positions a(n)

`aPos` est la définition `OMA.S_oeis_a289176.a` de l'énoncé du site, recopiée. -/

/-- Position (indexée à partir de 1) du n-ième 1, comme dans l'énoncé du site. -/
noncomputable def aPos (x : ℕ → ℕ) (n : ℕ) : ℕ := Nat.nth (fun i => x i = 1) (n - 1) + 1

theorem limit_of_density (x : ℕ → ℕ) (hinf : (setOf fun i => x i = 1).Infinite) (ρ : ℝ)
    (hρ : 0 < ρ)
    (hd : Tendsto (fun N : ℕ => (Nat.count (fun i => x i = 1) N : ℝ) / N) atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ => (aPos x n : ℝ) / n) atTop (𝓝 ρ⁻¹) := by
  set p : ℕ → Prop := fun i => x i = 1
  -- count p (aPos x n) = n pour n ≥ 1
  have hcount : ∀ n, 1 ≤ n → Nat.count p (aPos x n) = n := by
    intro n hn
    simp only [aPos]
    rw [Nat.count_succ, Nat.count_nth_of_infinite hinf, if_pos (Nat.nth_mem_of_infinite hinf _)]
    omega
  have hge : ∀ n, n ≤ aPos x n := by
    intro n
    simp only [aPos]
    have := (Nat.nth_strictMono hinf).id_le (n - 1)
    simp at this; omega
  have htop : Tendsto (aPos x) atTop atTop :=
    tendsto_atTop_mono hge tendsto_id
  have hcomp := hd.comp htop
  have hinv : Tendsto (fun n : ℕ => (n : ℝ) / aPos x n) atTop (𝓝 ρ) := by
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp]
    rw [show Nat.count (fun i => x i = 1) (aPos x n) = n from hcount n hn]
  have := hinv.inv₀ hρ.ne'
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [inv_div]

/-- Une équation de convolution u n = b n + Σ_{k ≤ n} p k · u (n − k), en séries formelles. -/
theorem mk_eq_of_renewal (p b u : ℕ → ℝ)
    (h : ∀ n, u n = b n + ∑ k ∈ range (n + 1), p k * u (n - k)) :
    PowerSeries.mk u = PowerSeries.mk b + PowerSeries.mk p * PowerSeries.mk u := by
  ext n
  rw [map_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  exact h n

/-- **Convolution** : si U n = [n = 0] + Σ p k U(n − k) et u n = β n + Σ p k u(n − k),
alors u n = Σ_{i ≤ n} β i · U (n − i). -/
theorem conv_eq_of_renewal (p β u U : ℕ → ℝ)
    (hU : ∀ n, U n = (if n = 0 then 1 else 0) + ∑ k ∈ range (n + 1), p k * U (n - k))
    (hu : ∀ n, u n = β n + ∑ k ∈ range (n + 1), p k * u (n - k)) :
    ∀ n, u n = ∑ i ∈ range (n + 1), β i * U (n - i) := by
  have h1 := mk_eq_of_renewal p (fun n => if n = 0 then 1 else 0) U hU
  have h2 := mk_eq_of_renewal p β u hu
  have hδ : PowerSeries.mk (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) = 1 := by
    ext n; simp [PowerSeries.coeff_one]
  rw [hδ] at h1
  set P := PowerSeries.mk p
  set Us := PowerSeries.mk U
  set us := PowerSeries.mk u
  set bs := PowerSeries.mk β
  have e1 : Us * (1 - P) = 1 := by
    calc Us * (1 - P) = Us - P * Us := by ring
      _ = 1 := by rw [sub_eq_iff_eq_add]; exact h1
  have e2 : us * (1 - P) = bs := by
    calc us * (1 - P) = us - P * us := by ring
      _ = bs := by rw [sub_eq_iff_eq_add]; exact h2
  have key : us = bs * Us := by
    calc us = us * (Us * (1 - P)) := by rw [e1, mul_one]
      _ = (us * (1 - P)) * Us := by ring
      _ = bs * Us := by rw [e2]
  intro n
  have := congrArg (PowerSeries.coeff n) key
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  simpa [us, bs, Us, PowerSeries.coeff_mk] using this

/-- La suite de renouvellement d'un noyau sous-stochastique reste dans [0, 1]. -/
theorem renewal_seq_bounds (p U : ℕ → ℝ) (hp0 : p 0 = 0) (hpnn : ∀ k, 0 ≤ p k)
    (hpsum : ∀ n, ∑ k ∈ range (n + 1), p k ≤ 1)
    (hU : ∀ n, U n = (if n = 0 then 1 else 0) + ∑ k ∈ range (n + 1), p k * U (n - k)) :
    ∀ n, 0 ≤ U n ∧ U n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hU 0]; simp [hp0]
    · rw [hU n, if_neg (by omega), zero_add]
      have hterm : ∀ k ∈ range (n + 1), 0 ≤ p k * U (n - k) ∧ p k * U (n - k) ≤ p k := by
        intro k hk
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp [hp0]
        · have := ih (n - k) (by simp at hk; omega)
          exact ⟨mul_nonneg (hpnn k) this.1, mul_le_of_le_one_right (hpnn k) this.2⟩
      exact ⟨sum_nonneg fun k hk => (hterm k hk).1,
        (sum_le_sum fun k hk => (hterm k hk).2).trans (hpsum n)⟩

end Assembly


-- ===== Glue.lean =====
/-!
# A289176, étape R1.H1 : raccord « arbre de renouvellement ⇒ hypothèses de `prefix_density` »

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Ce fichier suppose `Tree.lean` et `Assembly.lean` (compilation par concaténation :
`scripts/lean_bundle.sh`). Référence : `notes/assemblage_H1.md`, §§ 1 à 3.

* `wt_decomp` : décomposition d'un poids réel de la génération k par dernier ancêtre s₀.
* `A_sigma` : sous l'hypothèse K1, les descendants de profondeur j de l'unité ν sont les unités
  d'indices [c^[j] ν, c^[j] (ν+1)) ; d'où `piece_eq_wt`.
-/

namespace Glue

open Finset Filter Topology Tree

variable {S : Type*} [DecidableEq S] (ch : S → Multiset S) (s₀ : S)

theorem wt_nsmul (V : S → ℝ) (n : ℕ) (M : Multiset S) : wt V (n • M) = n * wt V M := by
  simp [wt, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]

theorem wt_finset_sum {ι : Type*} (V : S → ℝ) (s : Finset ι) (f : ι → Multiset S) :
    wt V (∑ i ∈ s, f i) = ∑ i ∈ s, wt V (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wt]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, wt_add, ih]

/-- **Décomposition des poids réels.** -/
theorem wt_decomp (V : S → ℝ) (L : Multiset S) (k : ℕ) :
    wt V (A ch L k) = ∑ i ∈ range (k + 1),
        (N ch s₀ L i : ℝ) * wt V ((tau ch s₀)^[k - i] {s₀}) +
      wt V ((tau ch s₀)^[k] (L.filter (· ≠ s₀))) := by
  rw [decomp ch s₀ L k, wt_add, wt_add, wt_nsmul, wt_finset_sum, sum_range_succ]
  simp only [wt_nsmul, Nat.sub_self, Function.iterate_zero, id]
  ring

/-- Réunion télescopique d'intervalles consécutifs. -/
theorem bind_Ico (c : ℕ → ℕ) (hmono : Monotone c) (σ : ℕ → S) (a b : ℕ) (hab : a ≤ b) :
    (Ico a b).val.bind (fun i => (Ico (c i) (c (i + 1))).val.map σ) =
      (Ico (c a) (c b)).val.map σ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hsplit : (Ico a (b + 1)).val = (Ico a b).val + {b} := by
      have h := Multiset.Ico_add_Ico_eq_Ico hab (Nat.le_succ b)
      simp only [Multiset.Ico] at h
      rw [← h, Nat.Ico_succ_singleton, Finset.singleton_val]
    have hsplit2 : (Ico (c a) (c (b + 1))).val =
        (Ico (c a) (c b)).val + (Ico (c b) (c (b + 1))).val := by
      have h := Multiset.Ico_add_Ico_eq_Ico (hmono hab) (hmono (Nat.le_succ b))
      simp only [Multiset.Ico] at h
      exact h.symm
    rw [hsplit, Multiset.add_bind, ih, Multiset.singleton_bind, hsplit2, Multiset.map_add]

/-- **K1 ⇒ descendants = intervalles d'indices.** -/
theorem A_sigma (c : ℕ → ℕ) (hmono : Monotone c) (σ : ℕ → S)
    (hK1 : ∀ M, ch (σ M) = (Ico (c M) (c (M + 1))).val.map σ) (ν : ℕ) :
    ∀ j, A ch {σ ν} j = (Ico (c^[j] ν) (c^[j] (ν + 1))).val.map σ := by
  intro j
  induction j with
  | zero =>
    simp [A]
  | succ j ih =>
    rw [A_succ, ih, gen, Multiset.bind_map, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    simp_rw [hK1]
    exact bind_Ico c hmono σ _ _ ((hmono.iterate j) (Nat.le_succ ν))

theorem piece_eq_wt (c : ℕ → ℕ) (hmono : Monotone c) (σ : ℕ → S)
    (hK1 : ∀ M, ch (σ M) = (Ico (c M) (c (M + 1))).val.map σ) (V : S → ℝ) (j ν : ℕ) :
    Assembly.piece c (fun i => V (σ i)) j ν = wt V (A ch {σ ν} j) := by
  rw [A_sigma ch c hmono σ hK1, Assembly.piece, wt, Multiset.map_map]
  rfl

/-! ## Bornes de comptage -/

theorem card_gen_le (h3 : ∀ s, Multiset.card (ch s) ≤ 3) (M : Multiset S) :
    Multiset.card (gen ch M) ≤ 3 * Multiset.card M := by
  induction M using Multiset.induction_on with
  | empty => simp [gen]
  | cons a M ih =>
    rw [← Multiset.singleton_add, gen_add, Multiset.card_add, Multiset.card_add]
    simp only [gen, Multiset.singleton_bind, Multiset.card_singleton] at ih ⊢
    have := h3 a; omega

theorem tau_le_gen (M : Multiset S) : tau ch s₀ M ≤ gen ch M := Multiset.filter_le _ _

theorem gen_mono {M M' : Multiset S} (h : M ≤ M') : gen ch M ≤ gen ch M' := by
  obtain ⟨T, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [gen_add]; exact Multiset.le_add_right _ _

theorem tau_iter_le_A (L : Multiset S) : ∀ k, (tau ch s₀)^[k] (L.filter (· ≠ s₀)) ≤ A ch L k
  | 0 => by simp [A]
  | k + 1 => by
    rw [Function.iterate_succ_apply', A_succ]
    exact (tau_le_gen ch s₀ _).trans (gen_mono ch (tau_iter_le_A L k))

/-- Terme de bord : au plus 3 fois la taille de l'arbre tabou précédent. -/
theorem b_le (h3 : ∀ s, Multiset.card (ch s) ≤ 3) (L : Multiset S) (n : ℕ) :
    b ch s₀ L (n + 1) ≤ 3 * Multiset.card ((tau ch s₀)^[n] (L.filter (· ≠ s₀))) := by
  simp only [b, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero n)]
  exact (Multiset.count_le_card _ _).trans (card_gen_le ch h3 _)

theorem g_le (h3 : ∀ s, Multiset.card (ch s) ≤ 3) (n : ℕ) :
    g ch s₀ (n + 1) ≤ 3 * Multiset.card ((tau ch s₀)^[n] {s₀}) := by
  rw [g_succ]
  exact (Multiset.count_le_card _ _).trans (card_gen_le ch h3 _)

theorem wt_le_card_mul (V : S → ℝ) (Q : ℝ) (M : Multiset S) (hQ : ∀ v ∈ M, V v ≤ Q) :
    wt V M ≤ Multiset.card M * Q := by
  have := Multiset.sum_map_le_sum_map V (fun _ => Q) hQ
  simpa [wt, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using this

theorem wt_nonneg (V : S → ℝ) (hV : ∀ v, 0 ≤ V v) (M : Multiset S) : 0 ≤ wt V M :=
  Multiset.sum_nonneg (fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx; exact hV v)

/-! ## Équations réelles normalisées par zⁿ -/

theorem wt_sub_smul (f h : S → ℝ) (ρ : ℝ) (M : Multiset S) :
    wt (fun s => f s - ρ * h s) M = wt f M - ρ * wt h M := by
  simp [wt, Multiset.sum_map_sub, Multiset.sum_map_mul_left]

theorem ren_real (L : Multiset S) (z : ℝ) (n : ℕ) :
    (N ch s₀ L n : ℝ) * z ^ n = (b ch s₀ L n : ℝ) * z ^ n +
      ∑ k ∈ range (n + 1), ((g ch s₀ k : ℝ) * z ^ k) * ((N ch s₀ L (n - k) : ℝ) * z ^ (n - k)) := by
  have h := congrArg (fun t : ℕ => (t : ℝ)) (renewal_eq ch s₀ L n)
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at h
  rw [h, add_mul, sum_mul]
  congr 1
  apply sum_congr rfl; intro k hk; simp at hk
  have : z ^ n = z ^ k * z ^ (n - k) := by rw [← pow_add]; congr 1; omega
  rw [this]; ring

theorem b_s0 (n : ℕ) : b ch s₀ {s₀} n = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp [b]
  · have h0 : ∀ k, (tau ch s₀)^[k] (0 : Multiset S) = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [tau, gen]
    simp [b, Multiset.filter_singleton, h0, gen]

theorem b_le_one_zero (w : S) : b ch s₀ {w} 0 ≤ 1 := by
  simp only [b, if_pos rfl]
  exact (Multiset.count_le_card _ _).trans (by simp)

theorem wt_decomp_z (V : S → ℝ) (L : Multiset S) (z : ℝ) (k : ℕ) :
    wt V (A ch L k) * z ^ k = ∑ i ∈ range (k + 1),
        ((N ch s₀ L i : ℝ) * z ^ i) * (wt V ((tau ch s₀)^[k - i] {s₀}) * z ^ (k - i)) +
      wt V ((tau ch s₀)^[k] (L.filter (· ≠ s₀))) * z ^ k := by
  rw [wt_decomp ch s₀ V L k, add_mul, sum_mul]
  congr 1
  apply sum_congr rfl; intro i hi; simp at hi
  have : z ^ k = z ^ i * z ^ (k - i) := by rw [← pow_add]; congr 1; omega
  rw [this]; ring

/-- Une suite positive finie de réels > 0 admet une borne inférieure > 0. -/
theorem exists_pos_le (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) : ∀ K, ∃ m > 0, ∀ k < K, m ≤ a k := by
  intro K
  induction K with
  | zero => exact ⟨1, one_pos, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ K ih =>
    obtain ⟨m, hm, hmk⟩ := ih
    refine ⟨min m (a K), lt_min hm (ha K), fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · exact (min_le_left _ _).trans (hmk k h)
    · exact min_le_right _ _

/-! ## Théorème principal du raccord -/

set_option maxHeartbeats 1000000 in
/-- **Densité sur les préfixes d'unités**, sous K1 (arbre de x), K2 (croissance taboue),
K3 (tailles), K4 (noyau p = g zⁿ de somme 1, suite de renouvellement U → L > 0) et K5. -/
theorem units_density (σ : ℕ → S) (c : ℕ → ℕ) (hc0 : c 0 = 0) (hmono : StrictMono c)
    (hstep : ∀ m, c (m + 1) ≤ c m + 3) (hgrow : ∀ m, 1 ≤ m → m + 1 ≤ c m)
    (hK1 : ∀ M, ch (σ M) = (Ico (c M) (c (M + 1))).val.map σ)
    (h3 : ∀ s, Multiset.card (ch s) ≤ 3)
    (one len : S → ℝ) (hone0 : ∀ s, 0 ≤ one s) (honelen : ∀ s, one s ≤ len s)
    (hlen0 : ∀ s, 0 < len s) (hone_s0 : 0 < one s₀)
    (V θ C z L : ℝ) (hV : 0 ≤ V) (hθ1 : 1 ≤ θ) (hC : 0 ≤ C) (hz0 : 0 < z) (hθz : θ * z < 1)
    (hK2 : ∀ ν n, (Multiset.card ((tau ch s₀)^[n] (({σ ν} : Multiset S).filter (· ≠ s₀))) : ℝ)
      ≤ V * θ ^ n)
    (hK2s : ∀ n, (Multiset.card ((tau ch s₀)^[n] {s₀}) : ℝ) ≤ V * θ ^ n)
    (hK3 : ∀ k i, i < c^[k] 1 → len (σ i) ≤ C * ((k : ℝ) + 1) ^ 2)
    (hK3s : ∀ n v, v ∈ (tau ch s₀)^[n] {s₀} → len v ≤ C * ((n : ℝ) + 1) ^ 2)
    (hp : HasSum (fun n => (g ch s₀ n : ℝ) * z ^ n) 1)
    (hL0 : 0 < L) (hU : Tendsto (fun n => (N ch s₀ {s₀} n : ℝ) * z ^ n) atTop (𝓝 L))
    (hK5 : ∃ k, 0 < b ch s₀ {σ 0} k) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∃ a > 0, ∀ k, a / z ^ k ≤ ∑ i ∈ range (c^[k] 1), len (σ i)) ∧
      ∀ η > 0, ∃ M0, ∀ M ≥ M0,
      |∑ i ∈ range M, (one (σ i) - ρ * len (σ i))| ≤ η * ∑ i ∈ range M, len (σ i) := by
  have hz1 : z < 1 := by nlinarith
  set r := θ * z with hr
  have hr0 : 0 ≤ r := by positivity
  have hθ0 : 0 ≤ θ := by linarith
  -- noyau et suite de renouvellement
  set p : ℕ → ℝ := fun n => (g ch s₀ n : ℝ) * z ^ n with hpdef
  have hp0 : p 0 = 0 := by simp [hpdef, g]
  have hpnn : ∀ k, 0 ≤ p k := fun k => by positivity
  have hpsum : ∀ n, ∑ k ∈ range (n + 1), p k ≤ 1 := fun n =>
    sum_le_hasSum (range (n + 1)) (fun i _ => hpnn i) hp
  set U : ℕ → ℝ := fun n => (N ch s₀ {s₀} n : ℝ) * z ^ n with hUdef
  have hUeq : ∀ n, U n = (if n = 0 then 1 else 0) + ∑ k ∈ range (n + 1), p k * U (n - k) := by
    intro n
    have h := ren_real ch s₀ {s₀} z n
    rw [b_s0] at h
    simp only [hUdef, hpdef]
    rw [h]
    split_ifs with hn
    · subst hn; simp
    · simp
  have hUb := Assembly.renewal_seq_bounds p U hp0 hpnn hpsum hUeq
  have hL1 : L ≤ 1 := le_of_tendsto' hU (fun n => (hUb n).2)
  have hUL : ∀ n, |U n - L| ≤ 1 := fun n => by
    rw [abs_le]; constructor <;> linarith [(hUb n).1, (hUb n).2]
  -- quantités par unité
  set u : ℕ → ℕ → ℝ := fun ν n => (N ch s₀ {σ ν} n : ℝ) * z ^ n with hudef
  set β : ℕ → ℕ → ℝ := fun ν n => (b ch s₀ {σ ν} n : ℝ) * z ^ n with hβdef
  have hueq : ∀ ν n, u ν n = β ν n + ∑ k ∈ range (n + 1), p k * u ν (n - k) :=
    fun ν n => ren_real ch s₀ {σ ν} z n
  have huconv : ∀ ν n, u ν n = ∑ i ∈ range (n + 1), β ν i * U (n - i) :=
    fun ν => Assembly.conv_eq_of_renewal p (β ν) (u ν) U hUeq (hueq ν)
  have hβ0 : ∀ ν i, 0 ≤ β ν i := fun ν i => by positivity
  set Cb : ℝ := 1 + 3 * V with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  have hβle : ∀ ν i, β ν i ≤ Cb * r ^ i := by
    intro ν i
    rcases i with _ | n
    · simp only [hβdef, pow_zero, mul_one]
      have h1 : (b ch s₀ {σ ν} 0 : ℝ) ≤ 1 := by exact_mod_cast b_le_one_zero ch s₀ (σ ν)
      linarith
    · have hb : (b ch s₀ {σ ν} (n + 1) : ℝ) ≤
          3 * (Multiset.card ((tau ch s₀)^[n] (({σ ν} : Multiset S).filter (· ≠ s₀))) : ℝ) := by
        exact_mod_cast b_le ch s₀ h3 {σ ν} n
      have hb2 : (b ch s₀ {σ ν} (n + 1) : ℝ) ≤ 3 * V * θ ^ (n + 1) := by
        calc _ ≤ 3 * (Multiset.card ((tau ch s₀)^[n]
              (({σ ν} : Multiset S).filter (· ≠ s₀))) : ℝ) := hb
          _ ≤ 3 * (V * θ ^ n) := by gcongr; exact hK2 ν n
          _ ≤ 3 * V * θ ^ (n + 1) := by
              rw [pow_succ]
              nlinarith [mul_nonneg (mul_nonneg hV (pow_nonneg hθ0 n)) (sub_nonneg.2 hθ1)]
      simp only [hβdef]
      calc (b ch s₀ {σ ν} (n + 1) : ℝ) * z ^ (n + 1) ≤ 3 * V * θ ^ (n + 1) * z ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hb2 (by positivity)
        _ = 3 * V * r ^ (n + 1) := by rw [hr, mul_pow]; ring
        _ ≤ Cb * r ^ (n + 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  have hgeom : Summable (fun i : ℕ => Cb * r ^ i) :=
    (summable_geometric_of_lt_one hr0 hθz).mul_left Cb
  have hsumβ : ∀ ν, Summable (β ν) := fun ν =>
    Summable.of_nonneg_of_le (hβ0 ν) (hβle ν) hgeom
  set Bu : ℝ := Cb / (1 - r) with hBu
  have htsumβ : ∀ ν, ∑' i, β ν i ≤ Bu := fun ν => by
    calc ∑' i, β ν i ≤ ∑' i : ℕ, Cb * r ^ i := Summable.tsum_le_tsum (hβle ν) (hsumβ ν) hgeom
      _ = Bu := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hθz, hBu, div_eq_mul_inv]
  set cst : ℕ → ℝ := fun ν => L * ∑' i, β ν i with hcst
  have hUconv := Assembly.uniform_conv U L 1 hU hUL β Cb r hCb0 hr0 hθz hβ0 hβle
  have hu_unif : ∀ ε > 0, ∃ J, ∀ j ≥ J, ∀ ν, |u ν j - cst ν| ≤ ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := hUconv ε hε
    exact ⟨J, fun j hj ν => by rw [huconv]; exact hJ j hj ν⟩
  have hu_nonneg : ∀ ν n, 0 ≤ u ν n := fun ν n => by positivity
  have hu_le : ∀ ν n, u ν n ≤ Bu := by
    intro ν n
    rw [huconv]
    calc ∑ i ∈ range (n + 1), β ν i * U (n - i) ≤ ∑ i ∈ range (n + 1), β ν i :=
          sum_le_sum fun i _ => mul_le_of_le_one_right (hβ0 ν i) (hUb _).2
      _ ≤ ∑' i, β ν i := Summable.sum_le_tsum _ (fun i _ => hβ0 ν i) (hsumβ ν)
      _ ≤ Bu := htsumβ ν
  have huB : ∀ ν n, |u ν n| ≤ Bu := fun ν n => by
    rw [abs_of_nonneg (hu_nonneg ν n)]; exact hu_le ν n
  have hcB : ∀ ν, |cst ν| ≤ Bu := fun ν => by
    have h0 : 0 ≤ ∑' i, β ν i := tsum_nonneg (hβ0 ν)
    rw [abs_of_nonneg (by positivity)]
    calc L * ∑' i, β ν i ≤ 1 * ∑' i, β ν i := by gcongr
      _ ≤ Bu := by rw [one_mul]; exact htsumβ ν
  -- poids de l'arbre de s₀
  have hsq : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ n) := by
    have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hθz
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
    have h0 := summable_geometric_of_lt_one hr0 hθz
    have := (h2.add (h1.mul_left 2)).add h0
    refine this.congr (fun n => ?_)
    simp only [pow_one]; ring
  set ℓ1 : ℕ → ℝ := fun n => wt one ((tau ch s₀)^[n] {s₀}) * z ^ n with hℓ1
  set ℓL : ℕ → ℝ := fun n => wt len ((tau ch s₀)^[n] {s₀}) * z ^ n with hℓL
  have hlen0' : ∀ v, 0 ≤ len v := fun v => (hlen0 v).le
  have hℓ1nn : ∀ n, 0 ≤ ℓ1 n := fun n =>
    mul_nonneg (wt_nonneg one hone0 _) (by positivity)
  have hℓLnn : ∀ n, 0 ≤ ℓL n := fun n =>
    mul_nonneg (wt_nonneg len hlen0' _) (by positivity)
  have hwt_mono : ∀ M : Multiset S, wt one M ≤ wt len M := fun M =>
    Multiset.sum_map_le_sum_map _ _ (fun v _ => honelen v)
  have hℓ1L : ∀ n, ℓ1 n ≤ ℓL n := fun n =>
    mul_le_mul_of_nonneg_right (hwt_mono _) (by positivity)
  have hℓLle : ∀ n, ℓL n ≤ V * C * (((n : ℝ) + 1) ^ 2 * r ^ n) := by
    intro n
    have hw := wt_le_card_mul len (C * ((n : ℝ) + 1) ^ 2) _ (hK3s n)
    have hQ : 0 ≤ C * ((n : ℝ) + 1) ^ 2 := by positivity
    have hcard := hK2s n
    calc ℓL n ≤ (V * θ ^ n) * (C * ((n : ℝ) + 1) ^ 2) * z ^ n := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hw.trans (mul_le_mul_of_nonneg_right hcard hQ)
      _ = V * C * (((n : ℝ) + 1) ^ 2 * r ^ n) := by rw [hr, mul_pow]; ring
  have hsumL : Summable ℓL :=
    Summable.of_nonneg_of_le hℓLnn hℓLle (hsq.mul_left (V * C))
  have hsum1 : Summable ℓ1 := Summable.of_nonneg_of_le hℓ1nn hℓ1L hsumL
  set Λ1 := ∑' n, ℓ1 n with hΛ1
  set ΛL := ∑' n, ℓL n with hΛL
  have hℓL0 : ℓL 0 = len s₀ := by simp [hℓL, wt]
  have hℓ10 : ℓ1 0 = one s₀ := by simp [hℓ1, wt]
  have hΛL0 : 0 < ΛL := lt_of_lt_of_le (hℓL0 ▸ hlen0 s₀) (hsumL.le_tsum 0 (fun j _ => hℓLnn j))
  have hΛ10 : 0 < Λ1 := lt_of_lt_of_le (hℓ10 ▸ hone_s0) (hsum1.le_tsum 0 (fun j _ => hℓ1nn j))
  set ρ := Λ1 / ΛL with hρ
  have hρ0 : 0 < ρ := div_pos hΛ10 hΛL0
  have hρΛ : Λ1 - ρ * ΛL = 0 := by rw [hρ]; field_simp; ring
  -- convergence uniforme des poids
  have hw1 := Assembly.uniform_weight u cst Bu huB hcB hu_unif ℓ1 hℓ1nn hsum1
  have hwL := Assembly.uniform_weight u cst Bu huB hcB hu_unif ℓL hℓLnn hsumL
  set Y : ℕ → ℕ → ℝ := fun j ν =>
    |∑ i ∈ range (j + 1), u ν i * ℓ1 (j - i) - cst ν * Λ1| +
      ρ * |∑ i ∈ range (j + 1), u ν i * ℓL (j - i) - cst ν * ΛL| with hY
  have hY0 : ∀ j ν, 0 ≤ Y j ν := fun j ν => by positivity
  have hconv_abs : ∀ (ℓ : ℕ → ℝ), (∀ n, 0 ≤ ℓ n) → ∀ j ν,
      |∑ i ∈ range (j + 1), u ν i * ℓ (j - i)| ≤ ∑ i ∈ range (j + 1), Bu * ℓ (j - i) := by
    intro ℓ hℓ j ν
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hℓ _)]
    exact mul_le_mul_of_nonneg_right (huB ν i) (hℓ _)
  have hYbdd : ∀ j, BddAbove (Set.range (Y j)) := by
    intro j
    refine ⟨(∑ i ∈ range (j + 1), Bu * ℓ1 (j - i) + Bu * Λ1) +
      ρ * (∑ i ∈ range (j + 1), Bu * ℓL (j - i) + Bu * ΛL), ?_⟩
    rintro _ ⟨ν, rfl⟩
    have hΛ1' : |cst ν * Λ1| ≤ Bu * Λ1 := by
      rw [abs_mul, abs_of_pos hΛ10]; exact mul_le_mul_of_nonneg_right (hcB ν) hΛ10.le
    have hΛL' : |cst ν * ΛL| ≤ Bu * ΛL := by
      rw [abs_mul, abs_of_pos hΛL0]; exact mul_le_mul_of_nonneg_right (hcB ν) hΛL0.le
    have a1 := (abs_sub _ _).trans (add_le_add (hconv_abs ℓ1 hℓ1nn j ν) hΛ1')
    have a2 := (abs_sub _ _).trans (add_le_add (hconv_abs ℓL hℓLnn j ν) hΛL')
    exact add_le_add a1 (mul_le_mul_of_nonneg_left a2 hρ0.le)
  set ε : ℕ → ℝ := fun j => ⨆ ν, Y j ν with hεdef
  have hYε : ∀ j ν, Y j ν ≤ ε j := fun j ν => le_ciSup (hYbdd j) ν
  have hε0 : ∀ j, 0 ≤ ε j := fun j => (hY0 j 0).trans (hYε j 0)
  have hε : Tendsto ε atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨J1, hJ1⟩ := hw1 (δ / 4) (by positivity)
    obtain ⟨J2, hJ2⟩ := hwL (δ / (4 * (ρ + 1))) (by positivity)
    refine ⟨max J1 J2, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε0 j)]
    have hle : ε j ≤ δ / 2 := by
      apply ciSup_le
      intro ν
      have e1 := hJ1 j (le_of_max_le_left hj) ν
      have e2 := hJ2 j (le_of_max_le_right hj) ν
      have e3 : ρ * (δ / (4 * (ρ + 1))) ≤ δ / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc Y j ν ≤ δ / 4 + ρ * (δ / (4 * (ρ + 1))) :=
            add_le_add e1 (mul_le_mul_of_nonneg_left e2 hρ0.le)
        _ ≤ δ / 2 := by linarith
    linarith
  -- borne sur les pièces
  set f : S → ℝ := fun s => one s - ρ * len s with hf
  set C' : ℝ := (1 + ρ) * V * C with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have hmem : ∀ j ν v, v ∈ (tau ch s₀)^[j] (({σ ν} : Multiset S).filter (· ≠ s₀)) →
      ∃ i, c^[j] ν ≤ i ∧ i < c^[j] (ν + 1) ∧ σ i = v := by
    intro j ν v hv
    have h1 := Multiset.mem_of_le (tau_iter_le_A ch s₀ {σ ν} j) hv
    rw [A_sigma ch c hmono.monotone σ hK1] at h1
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp h1
    rw [Finset.mem_val, Finset.mem_Ico] at hi
    exact ⟨i, hi.1, hi.2, rfl⟩
  have hpiece : ∀ k j ν, c^[j] (ν + 1) < c^[k] 1 →
      |Assembly.piece c (fun i => one (σ i) - ρ * len (σ i)) j ν| ≤
        ε j / z ^ j + C' * ((k : ℝ) + 1) ^ 2 * θ ^ j := by
    intro k j ν hk
    have hpw : Assembly.piece c (fun i => one (σ i) - ρ * len (σ i)) j ν =
        wt f (A ch {σ ν} j) := piece_eq_wt ch c hmono.monotone σ hK1 f j ν
    rw [hpw]
    set M := (tau ch s₀)^[j] (({σ ν} : Multiset S).filter (· ≠ s₀)) with hM
    have hdec := wt_decomp_z ch s₀ f {σ ν} z j
    have hconvf : ∑ i ∈ range (j + 1), ((N ch s₀ {σ ν} i : ℝ) * z ^ i) *
          (wt f ((tau ch s₀)^[j - i] {s₀}) * z ^ (j - i)) =
        (∑ i ∈ range (j + 1), u ν i * ℓ1 (j - i) - cst ν * Λ1) -
          ρ * (∑ i ∈ range (j + 1), u ν i * ℓL (j - i) - cst ν * ΛL) +
          cst ν * (Λ1 - ρ * ΛL) := by
      have : ∀ i ∈ range (j + 1), ((N ch s₀ {σ ν} i : ℝ) * z ^ i) *
          (wt f ((tau ch s₀)^[j - i] {s₀}) * z ^ (j - i)) =
          u ν i * ℓ1 (j - i) - ρ * (u ν i * ℓL (j - i)) := by
        intro i _
        simp only [hudef, hℓ1, hℓL, hf]
        rw [wt_sub_smul]; ring
      rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum]; ring
    rw [hρΛ, mul_zero, add_zero] at hconvf
    have hconv_le : |∑ i ∈ range (j + 1), ((N ch s₀ {σ ν} i : ℝ) * z ^ i) *
          (wt f ((tau ch s₀)^[j - i] {s₀}) * z ^ (j - i))| ≤ ε j := by
      rw [hconvf]
      refine ((abs_sub _ _).trans ?_).trans (hYε j ν)
      simp only [hY, abs_mul, abs_of_pos hρ0]; rfl
    have hzj : 0 < z ^ j := by positivity
    have hwA : wt f (A ch {σ ν} j) = (∑ i ∈ range (j + 1), ((N ch s₀ {σ ν} i : ℝ) * z ^ i) *
          (wt f ((tau ch s₀)^[j - i] {s₀}) * z ^ (j - i))) / z ^ j + wt f M := by
      rw [div_add' _ _ _ hzj.ne', eq_div_iff hzj.ne']
      exact hdec
    rw [hwA]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hzj]
      exact div_le_div_of_nonneg_right hconv_le hzj.le
    · -- queue : au plus V θ^j unités de taille ≤ C (k+1)²
      have hQ : ∀ v ∈ M, len v ≤ C * ((k : ℝ) + 1) ^ 2 := by
        intro v hv
        obtain ⟨i, _, hi2, rfl⟩ := hmem j ν v hv
        exact hK3 k i (lt_trans hi2 hk)
      have hwL' := wt_le_card_mul len _ M hQ
      have hcard := hK2 ν j
      have h1 := wt_nonneg one hone0 M
      have h2 := hwt_mono M
      have hfM : wt f M = wt one M - ρ * wt len M := wt_sub_smul one len ρ M
      have hQ0 : 0 ≤ C * ((k : ℝ) + 1) ^ 2 := by positivity
      have hcQ : (Multiset.card M : ℝ) * (C * ((k : ℝ) + 1) ^ 2) ≤
          V * θ ^ j * (C * ((k : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_right hcard hQ0
      have hT : wt len M ≤ V * θ ^ j * (C * ((k : ℝ) + 1) ^ 2) := hwL'.trans hcQ
      have hT0 : 0 ≤ V * θ ^ j * (C * ((k : ℝ) + 1) ^ 2) := by positivity
      have hρT := mul_le_mul_of_nonneg_left hT hρ0.le
      have hρL := mul_nonneg hρ0.le (h1.trans h2)
      have hρT0 := mul_nonneg hρ0.le hT0
      have : C' * ((k : ℝ) + 1) ^ 2 * θ ^ j =
          V * θ ^ j * (C * ((k : ℝ) + 1) ^ 2) + ρ * (V * θ ^ j * (C * ((k : ℝ) + 1) ^ 2)) := by
        rw [hC']; ring
      rw [hfM, abs_le, this]
      constructor <;> linarith
  -- borne inférieure sur la longueur des préfixes c^[k] 1
  obtain ⟨k0, hk0⟩ := hK5
  have hβpos : 0 < ∑' i, β 0 i := by
    have : 0 < β 0 k0 := by
      simp only [hβdef]; exact mul_pos (by exact_mod_cast hk0) (by positivity)
    exact lt_of_lt_of_le this ((hsumβ 0).le_tsum k0 (fun j _ => hβ0 0 j))
  set m := cst 0 * ΛL with hm
  have hm0 : 0 < m := mul_pos (mul_pos hL0 hβpos) hΛL0
  obtain ⟨J, hJ⟩ := hwL (m / 2) (by positivity)
  have hcmono : ∀ k, c^[k] 0 < c^[k] 1 := fun k => (hmono.iterate k) Nat.zero_lt_one
  set aa : ℕ → ℝ := fun k => wt len (A ch {σ 0} k) * z ^ k with haa
  have haa_pos : ∀ k, 0 < aa k := by
    intro k
    apply mul_pos _ (by positivity)
    rw [A_sigma ch c hmono.monotone σ hK1, wt, Multiset.map_map]
    show 0 < ∑ i ∈ Ico (c^[k] 0) (c^[k] 1), len (σ i)
    exact Finset.sum_pos (fun i _ => hlen0 _) (Finset.nonempty_Ico.2 (hcmono k))
  obtain ⟨m', hm', hm'le⟩ := exists_pos_le aa haa_pos J
  set a := min (m / 2) m' with ha
  have ha0 : 0 < a := lt_min (by positivity) hm'
  have hlow : ∀ k, a / z ^ k ≤ ∑ i ∈ range (c^[k] 1), len (σ i) := by
    intro k
    have hsum := Assembly.sum_pieces c hc0 hmono.monotone (fun i => len (σ i)) k 1
    rw [sum_range_one] at hsum
    rw [← hsum, piece_eq_wt ch c hmono.monotone σ hK1 len k 0]
    have hzk : 0 < z ^ k := by positivity
    rw [div_le_iff₀ hzk]
    show a ≤ aa k
    rcases lt_or_ge k J with hkJ | hkJ
    · exact (min_le_right _ _).trans (hm'le k hkJ)
    · have hdec := wt_decomp_z ch s₀ len {σ 0} z k
      have htail : 0 ≤ wt len ((tau ch s₀)^[k] (({σ 0} : Multiset S).filter (· ≠ s₀))) * z ^ k :=
        mul_nonneg (wt_nonneg len hlen0' _) hzk.le
      have hJk := hJ k hkJ 0
      rw [abs_le] at hJk
      have hconv : ∑ i ∈ range (k + 1), ((N ch s₀ {σ 0} i : ℝ) * z ^ i) *
          (wt len ((tau ch s₀)^[k - i] {s₀}) * z ^ (k - i)) =
          ∑ i ∈ range (k + 1), u 0 i * ℓL (k - i) := rfl
      have : aa k = ∑ i ∈ range (k + 1), u 0 i * ℓL (k - i) +
          wt len ((tau ch s₀)^[k] (({σ 0} : Multiset S).filter (· ≠ s₀))) * z ^ k := by
        rw [← hconv]; exact hdec
      rw [this]
      have : a ≤ m / 2 := min_le_left _ _
      linarith [hJk.1]
  exact ⟨ρ, hρ0, ⟨a, ha0, hlow⟩, Assembly.prefix_density c hc0 hmono hstep hgrow
    (fun i => one (σ i) - ρ * len (σ i)) (fun i => len (σ i)) (fun i => hlen0' _)
    z θ C' a hz0 hz1 hθ0 hθz hC'0 ha0 ε hε0 hε hpiece hlow⟩

/-! ## Des unités aux lettres -/

omit [DecidableEq S] in
/-- Si x est la concaténation des mots des unités σ 0, σ 1, … (longueurs `lenN`, nombres de 1
`oneN`), si la densité des 1 sur les préfixes d'unités tend vers ρ > 0 et si chaque unité est
petite devant le préfixe qui la précède, alors a(n)/n → 1/ρ. -/
theorem letters_limit (x : ℕ → ℕ) (σ : ℕ → S) (lenN oneN : S → ℕ)
    (hlen1 : ∀ s, 1 ≤ lenN s) (hone_le : ∀ s, oneN s ≤ lenN s)
    (hcount : ∀ M, Nat.count (fun i => x i = 1) (∑ i ∈ range M, lenN (σ i)) =
      ∑ i ∈ range M, oneN (σ i))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hdens : ∀ η > 0, ∃ M0, ∀ M ≥ M0, |∑ i ∈ range M, ((oneN (σ i) : ℝ) - ρ * lenN (σ i))| ≤
      η * ∑ i ∈ range M, (lenN (σ i) : ℝ))
    (hsmall : ∀ η > 0, ∃ M0, ∀ M ≥ M0, (lenN (σ M) : ℝ) ≤ η * ∑ i ∈ range M, (lenN (σ i) : ℝ)) :
    Tendsto (fun n => (Assembly.aPos x n : ℝ) / n) atTop (𝓝 ρ⁻¹) := by
  set Λ : ℕ → ℕ := fun M => ∑ i ∈ range M, lenN (σ i) with hΛ
  have hΛsucc : ∀ M, Λ (M + 1) = Λ M + lenN (σ M) := fun M => sum_range_succ _ _
  have hΛmono : StrictMono Λ := strictMono_nat_of_lt_succ (fun M => by
    rw [hΛsucc]; have := hlen1 (σ M); omega)
  have hΛge : ∀ M, M ≤ Λ M := fun M => hΛmono.id_le M
  have hΛ0 : Λ 0 = 0 := by simp [hΛ]
  have hloc : ∀ N, ∃ M, Λ M ≤ N ∧ N < Λ (M + 1) := by
    intro N
    have hex : ∃ M, N < Λ (M + 1) := ⟨N, by have := hΛge (N + 1); omega⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases h : Nat.find hex with _ | M'
    · rw [hΛ0]; exact Nat.zero_le _
    · have := Nat.find_min hex (show M' < Nat.find hex by omega)
      exact not_lt.mp this
  have hcnt_le : ∀ N M, Λ M ≤ N → N < Λ (M + 1) →
      Nat.count (fun i => x i = 1) (Λ M) ≤ Nat.count (fun i => x i = 1) N ∧
      Nat.count (fun i => x i = 1) N ≤ Nat.count (fun i => x i = 1) (Λ M) + lenN (σ M) := by
    intro N M h1 h2
    have a := Nat.count_monotone (fun i => x i = 1) h1
    have b := Nat.count_monotone (fun i => x i = 1) h2.le
    have c1 : Nat.count (fun i => x i = 1) (Λ (M + 1)) =
        Nat.count (fun i => x i = 1) (Λ M) + oneN (σ M) := by
      simp only [hΛ]; rw [hcount, hcount, sum_range_succ]
    have := hone_le (σ M)
    exact ⟨a, by omega⟩
  have hd : Tendsto (fun N => (Nat.count (fun i => x i = 1) N : ℝ) / N) atTop (𝓝 ρ) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨M1, hM1⟩ := hdens (δ / 4) (by positivity)
    obtain ⟨M2, hM2⟩ := hsmall (δ / (4 * (1 + ρ))) (by positivity)
    refine ⟨Λ (max M1 M2) + 1, fun N hN => ?_⟩
    obtain ⟨M, h1, h2⟩ := hloc N
    have hM : max M1 M2 ≤ M := by
      by_contra hc
      have := hΛmono.monotone (show M + 1 ≤ max M1 M2 by omega)
      omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    obtain ⟨c1, c2⟩ := hcnt_le N M h1 h2
    have c1' : (Nat.count (fun i => x i = 1) (Λ M) : ℝ) ≤ Nat.count (fun i => x i = 1) N := by
      exact_mod_cast c1
    have c2' : (Nat.count (fun i => x i = 1) N : ℝ) ≤
        Nat.count (fun i => x i = 1) (Λ M) + lenN (σ M) := by exact_mod_cast c2
    have h1' : (Λ M : ℝ) ≤ N := by exact_mod_cast h1
    have h2' : (N : ℝ) ≤ Λ M + lenN (σ M) := by
      have : N ≤ Λ M + lenN (σ M) := by rw [← hΛsucc]; exact h2.le
      exact_mod_cast this
    have hL : (Λ M : ℝ) = ∑ i ∈ range M, (lenN (σ i) : ℝ) := by simp [hΛ]
    have hO : (Nat.count (fun i => x i = 1) (Λ M) : ℝ) = ∑ i ∈ range M, (oneN (σ i) : ℝ) := by
      simp only [hΛ]; rw [hcount]; simp
    have e1 := hM1 M (le_of_max_le_left hM)
    have e2 := hM2 M (le_of_max_le_right hM)
    rw [sum_sub_distrib, ← mul_sum, ← hO, ← hL, abs_le] at e1
    rw [← hL] at e2
    have hΛ0' : (0 : ℝ) ≤ Λ M := Nat.cast_nonneg _
    have e2' : (1 + ρ) * (lenN (σ M) : ℝ) ≤ δ / 4 * Λ M := by
      calc (1 + ρ) * (lenN (σ M) : ℝ) ≤ (1 + ρ) * (δ / (4 * (1 + ρ)) * Λ M) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = δ / 4 * Λ M := by field_simp
    have f1 := mul_le_mul_of_nonneg_left h1' hρ.le
    have f2 := mul_le_mul_of_nonneg_left h2' hρ.le
    have f3 := mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ δ / 4 by positivity)
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNpos]; nlinarith
  have hinf : (setOf fun i => x i = 1).Infinite := by
    intro hfin
    have hb : ∀ N, Nat.count (fun i => x i = 1) N ≤ hfin.toFinset.card :=
      fun N => Nat.count_le_card hfin N
    have h0 : Tendsto (fun N : ℕ => (Nat.count (fun i => x i = 1) N : ℝ) / N) atTop (𝓝 0) := by
      apply squeeze_zero (g := fun N : ℕ => (hfin.toFinset.card : ℝ) / N) (fun N => by positivity)
        (fun N => div_le_div_of_nonneg_right (by exact_mod_cast hb N) (Nat.cast_nonneg N))
      exact tendsto_const_div_atTop_nhds_zero_nat _
    have := tendsto_nhds_unique hd h0
    linarith
  exact Assembly.limit_of_density x hinf ρ hρ hd

/-- Une unité est petite devant le préfixe qui la précède : taille ≤ C(k+1)² avant c^[k] 1, et
préfixe c^[k] 1 de longueur ≥ a z^(−k). -/
theorem small_of_bounds (c : ℕ → ℕ) (hgrow : ∀ m, 1 ≤ m → m + 1 ≤ c m) (len : ℕ → ℝ)
    (hlen0 : ∀ i, 0 ≤ len i) (C z a : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (ha : 0 < a)
    (hK3 : ∀ k i, i < c^[k] 1 → len i ≤ C * ((k : ℝ) + 1) ^ 2)
    (hlow : ∀ k, a / z ^ k ≤ ∑ i ∈ range (c^[k] 1), len i) :
    ∀ η > 0, ∃ M0, ∀ M ≥ M0, len M ≤ η * ∑ i ∈ range M, len i := by
  intro η hη
  have hn : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hz0]; exact hz1
  have hsq : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * z ^ n) := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
    have h0 := summable_geometric_of_lt_one hz0.le hz1
    refine ((h2.add (h1.mul_left 2)).add h0).congr (fun n => ?_)
    simp only [pow_one]; ring
  have ht : Tendsto (fun j : ℕ => C * ((((j + 1 : ℕ) : ℝ) + 1) ^ 2 * z ^ (j + 1))) atTop (𝓝 0) := by
    have := (hsq.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).const_mul C
    simpa using this
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 (η * a * z) (by positivity))
  have hge := Assembly.iterate_one_ge c hgrow
  have hmonoK : Monotone (fun k => c^[k] 1) := monotone_nat_of_le_succ (fun k => by
    simp only [Function.iterate_succ_apply']
    have := hgrow (c^[k] 1) (by have := hge k; omega)
    omega)
  refine ⟨c^[K] 1, fun M hM => ?_⟩
  have hex : ∃ k, M < c^[k] 1 := ⟨M, by have := hge M; omega⟩
  have hk1 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, Function.iterate_zero_apply] at this
    have := hge K
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk1
  have hMj : M < c^[j + 1] 1 := by have := Nat.find_spec hex; rwa [hj] at this
  have hjM : c^[j] 1 ≤ M := not_lt.mp (Nat.find_min hex (by omega))
  have hjK : K ≤ j := by
    by_contra hc
    have := hmonoK (show j + 1 ≤ K by omega)
    simp only at this
    omega
  have hlenM := hK3 (j + 1) M hMj
  have hsum : a / z ^ j ≤ ∑ i ∈ range M, len i :=
    (hlow j).trans (sum_le_sum_of_subset_of_nonneg (range_mono hjM) (fun i _ _ => hlen0 i))
  have hKj := hK j hjK
  have hzj : 0 < z ^ j := by positivity
  rw [pow_succ z j] at hKj
  have hb : C * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 * z ^ j < η * a := by
    have : C * ((((j + 1 : ℕ) : ℝ) + 1) ^ 2 * (z ^ j * z)) =
        (C * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 * z ^ j) * z := by ring
    rw [this] at hKj
    exact lt_of_mul_lt_mul_right (by linarith) hz0.le
  have hb' : C * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ η * (a / z ^ j) := by
    rw [mul_div_assoc', le_div_iff₀ hzj]; exact hb.le
  calc len M ≤ C * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := hlenM
    _ ≤ η * (a / z ^ j) := hb'
    _ ≤ η * ∑ i ∈ range M, len i := mul_le_mul_of_nonneg_left hsum hη.le

/-- **R1.H1 abstrait** : sous K1 à K5, et si x est la concaténation des mots des unités σ i,
la limite de a(n)/n existe. -/
theorem limit_exists (x : ℕ → ℕ) (σ : ℕ → S) (c : ℕ → ℕ) (hc0 : c 0 = 0) (hmono : StrictMono c)
    (hstep : ∀ m, c (m + 1) ≤ c m + 3) (hgrow : ∀ m, 1 ≤ m → m + 1 ≤ c m)
    (hK1 : ∀ M, ch (σ M) = (Ico (c M) (c (M + 1))).val.map σ)
    (h3 : ∀ s, Multiset.card (ch s) ≤ 3)
    (lenN oneN : S → ℕ) (hlen1 : ∀ s, 1 ≤ lenN s) (hone_le : ∀ s, oneN s ≤ lenN s)
    (hone_s0 : 0 < oneN s₀)
    (hcount : ∀ M, Nat.count (fun i => x i = 1) (∑ i ∈ range M, lenN (σ i)) =
      ∑ i ∈ range M, oneN (σ i))
    (V θ C z L : ℝ) (hV : 0 ≤ V) (hθ1 : 1 ≤ θ) (hC : 0 ≤ C) (hz0 : 0 < z) (hθz : θ * z < 1)
    (hK2 : ∀ ν n, (Multiset.card ((tau ch s₀)^[n] (({σ ν} : Multiset S).filter (· ≠ s₀))) : ℝ)
      ≤ V * θ ^ n)
    (hK2s : ∀ n, (Multiset.card ((tau ch s₀)^[n] {s₀}) : ℝ) ≤ V * θ ^ n)
    (hK3 : ∀ k i, i < c^[k] 1 → (lenN (σ i) : ℝ) ≤ C * ((k : ℝ) + 1) ^ 2)
    (hK3s : ∀ n v, v ∈ (tau ch s₀)^[n] {s₀} → (lenN v : ℝ) ≤ C * ((n : ℝ) + 1) ^ 2)
    (hp : HasSum (fun n => (g ch s₀ n : ℝ) * z ^ n) 1)
    (hL0 : 0 < L) (hU : Tendsto (fun n => (N ch s₀ {s₀} n : ℝ) * z ^ n) atTop (𝓝 L))
    (hK5 : ∃ k, 0 < b ch s₀ {σ 0} k) :
    ∃ m : ℝ, Tendsto (fun n => (Assembly.aPos x n : ℝ) / n) atTop (𝓝 m) := by
  have hz1 : z < 1 := by nlinarith
  obtain ⟨ρ, hρ, ⟨a, ha, hlow⟩, hdens⟩ := units_density ch s₀ σ c hc0 hmono hstep hgrow hK1 h3
    (fun s => (oneN s : ℝ)) (fun s => (lenN s : ℝ)) (fun s => Nat.cast_nonneg _)
    (fun s => by exact_mod_cast hone_le s) (fun s => by have := hlen1 s; positivity)
    (by exact_mod_cast hone_s0) V θ C z L hV hθ1 hC hz0 hθz hK2 hK2s hK3 hK3s hp hL0 hU hK5
  have hsmall := small_of_bounds c hgrow (fun i => (lenN (σ i) : ℝ)) (fun i => Nat.cast_nonneg _)
    C z a hz0 hz1 ha hK3 hlow
  exact ⟨ρ⁻¹, letters_limit x σ lenN oneN hlen1 hone_le hcount ρ hρ hdens hsmall⟩

/-! ## K4 : limite de la suite de renouvellement (via `Renewal.renewal`) -/

/-- Si Σ g(n) zⁿ = 1, si la croissance taboue de s₀ est ≤ V θⁿ avec θz < 1 et si
g(a), g(a+1) > 0 (apériodicité), alors N{s₀}(n) zⁿ → L > 0. Nécessite `Renewal.lean`. -/
theorem renewal_limit (h3 : ∀ s, Multiset.card (ch s) ≤ 3) (V θ z : ℝ) (hV : 0 ≤ V)
    (hθ1 : 1 ≤ θ) (hz0 : 0 < z) (hθz : θ * z < 1)
    (hK2s : ∀ n, (Multiset.card ((tau ch s₀)^[n] {s₀}) : ℝ) ≤ V * θ ^ n)
    (hp : HasSum (fun n => (g ch s₀ n : ℝ) * z ^ n) 1)
    {a : ℕ} (ha : 1 ≤ a) (hga : 0 < g ch s₀ a) (hga1 : 0 < g ch s₀ (a + 1)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => (N ch s₀ {s₀} n : ℝ) * z ^ n) atTop (𝓝 L) := by
  have hz1 : z < 1 := by nlinarith
  have hθ0 : 0 ≤ θ := by linarith
  set r := θ * z with hr
  have hr0 : 0 ≤ r := by positivity
  set p : ℕ → ℝ := fun n => (g ch s₀ n : ℝ) * z ^ n with hpdef
  set bb : ℕ → ℝ := fun n => if n = 0 then 1 else 0 with hbb
  set U : ℕ → ℝ := fun n => (N ch s₀ {s₀} n : ℝ) * z ^ n with hUdef
  have h : Renewal.Hyp p bb U := by
    refine ⟨by simp [hpdef, g], fun k => by positivity, hp, fun n => by
      simp only [hbb]; split_ifs <;> norm_num, fun n => ?_⟩
    have e := ren_real ch s₀ {s₀} z n
    rw [b_s0] at e
    simp only [hUdef, hpdef, hbb]
    rw [e]
    split_ifs with hn
    · subst hn; simp
    · simp
  -- borne géométrique sur p(n+1)
  have hpb : ∀ n, p (n + 1) ≤ 3 * V * r ^ n := by
    intro n
    have hg : (g ch s₀ (n + 1) : ℝ) ≤ 3 * (Multiset.card ((tau ch s₀)^[n] {s₀}) : ℝ) := by
      exact_mod_cast g_le ch s₀ h3 n
    have hg2 : (g ch s₀ (n + 1) : ℝ) ≤ 3 * V * θ ^ n := by
      have := hK2s n; nlinarith
    have hzn : z ^ (n + 1) ≤ z ^ n := pow_le_pow_of_le_one hz0.le hz1.le (Nat.le_succ n)
    simp only [hpdef]
    calc (g ch s₀ (n + 1) : ℝ) * z ^ (n + 1) ≤ 3 * V * θ ^ n * z ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hg2 (by positivity)
      _ ≤ 3 * V * θ ^ n * z ^ n := mul_le_mul_of_nonneg_left hzn (by positivity)
      _ = 3 * V * r ^ n := by rw [hr, mul_pow]; ring
  have hgeom : Summable (fun j : ℕ => r ^ j) := summable_geometric_of_lt_one hr0 hθz
  have htail_eq : ∀ k, Renewal.tail p k = ∑' j, p (j + (k + 1)) := by
    intro k
    have := hp.summable.sum_add_tsum_nat_add (k + 1)
    rw [hp.tsum_eq] at this
    simp only [Renewal.tail]; linarith
  have htail_le : ∀ k, Renewal.tail p k ≤ 3 * V * r ^ k * (1 - r)⁻¹ := by
    intro k
    rw [htail_eq]
    have hle : ∀ j, p (j + (k + 1)) ≤ 3 * V * r ^ k * r ^ j := fun j => by
      have := hpb (j + k)
      rw [show j + (k + 1) = j + k + 1 by ring]
      calc p (j + k + 1) ≤ 3 * V * r ^ (j + k) := this
        _ = 3 * V * r ^ k * r ^ j := by rw [pow_add]; ring
    have hs : Summable (fun j => 3 * V * r ^ k * r ^ j) := hgeom.mul_left _
    calc ∑' j, p (j + (k + 1)) ≤ ∑' j, 3 * V * r ^ k * r ^ j :=
          Summable.tsum_le_tsum hle ((summable_nat_add_iff (k + 1)).mpr hp.summable) hs
      _ = 3 * V * r ^ k * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hθz]
  have hr : Summable (Renewal.tail p) := by
    refine Summable.of_nonneg_of_le (fun k => Renewal.tail_nonneg h k) htail_le ?_
    have := (hgeom.mul_left (3 * V)).mul_right (1 - r)⁻¹
    simpa using this
  have hb : Summable bb := (hasSum_ite_eq 0 (1 : ℝ)).summable
  have hlim := Renewal.renewal h hb hr ha (by simp only [hpdef]; positivity)
    (by simp only [hpdef]; positivity)
  have hbsum : ∑' n, bb n = 1 := (hasSum_ite_eq 0 (1 : ℝ)).tsum_eq
  have hμ : 0 < ∑' k, Renewal.tail p k := by
    have h0 : Renewal.tail p 0 = 1 := Renewal.tail_zero h
    exact lt_of_lt_of_le (by rw [h0]; norm_num)
      (hr.le_tsum 0 (fun j _ => Renewal.tail_nonneg h j))
  refine ⟨(∑' n, bb n) / ∑' k, Renewal.tail p k, ?_, hlim⟩
  rw [hbsum]; exact div_pos one_pos hμ

/-- **R1.H1 abstrait, forme finale** : K4 réduit à Σ g(n) zⁿ = 1 et g(a), g(a+1) > 0. -/
theorem limit_exists' (x : ℕ → ℕ) (σ : ℕ → S) (c : ℕ → ℕ) (hc0 : c 0 = 0)
    (hmono : StrictMono c)
    (hstep : ∀ m, c (m + 1) ≤ c m + 3) (hgrow : ∀ m, 1 ≤ m → m + 1 ≤ c m)
    (hK1 : ∀ M, ch (σ M) = (Ico (c M) (c (M + 1))).val.map σ)
    (h3 : ∀ s, Multiset.card (ch s) ≤ 3)
    (lenN oneN : S → ℕ) (hlen1 : ∀ s, 1 ≤ lenN s) (hone_le : ∀ s, oneN s ≤ lenN s)
    (hone_s0 : 0 < oneN s₀)
    (hcount : ∀ M, Nat.count (fun i => x i = 1) (∑ i ∈ range M, lenN (σ i)) =
      ∑ i ∈ range M, oneN (σ i))
    (V θ C z : ℝ) (hV : 0 ≤ V) (hθ1 : 1 ≤ θ) (hC : 0 ≤ C) (hz0 : 0 < z) (hθz : θ * z < 1)
    (hK2 : ∀ ν n, (Multiset.card ((tau ch s₀)^[n] (({σ ν} : Multiset S).filter (· ≠ s₀))) : ℝ)
      ≤ V * θ ^ n)
    (hK2s : ∀ n, (Multiset.card ((tau ch s₀)^[n] {s₀}) : ℝ) ≤ V * θ ^ n)
    (hK3 : ∀ k i, i < c^[k] 1 → (lenN (σ i) : ℝ) ≤ C * ((k : ℝ) + 1) ^ 2)
    (hK3s : ∀ n v, v ∈ (tau ch s₀)^[n] {s₀} → (lenN v : ℝ) ≤ C * ((n : ℝ) + 1) ^ 2)
    (hp : HasSum (fun n => (g ch s₀ n : ℝ) * z ^ n) 1)
    {a : ℕ} (ha : 1 ≤ a) (hga : 0 < g ch s₀ a) (hga1 : 0 < g ch s₀ (a + 1))
    (hK5 : ∃ k, 0 < b ch s₀ {σ 0} k) :
    ∃ m : ℝ, Tendsto (fun n => (Assembly.aPos x n : ℝ) / n) atTop (𝓝 m) := by
  obtain ⟨L, hL0, hU⟩ := renewal_limit ch s₀ h3 V θ z hV hθ1 hz0 hθz hK2s hp ha hga hga1
  exact limit_exists ch s₀ x σ c hc0 hmono hstep hgrow hK1 h3 lenN oneN hlen1 hone_le hone_s0
    hcount V θ C z L hV hθ1 hC hz0 hθz hK2 hK2s hK3 hK3s hp hL0 hU hK5

/-! ## K4 : existence de z* (valeurs intermédiaires) -/

omit [DecidableEq S] in
/-- Si g(0) = 0, g(n+1) ≤ 3 V θⁿ, θ z₁ < 1 et une somme partielle de G(z₁) vaut au moins 1,
alors il existe z* ∈ (0, z₁] avec Σ g(n) z*ⁿ = 1. -/
theorem exists_root (gg : ℕ → ℕ) (V θ : ℝ) (hV : 0 ≤ V) (hθ1 : 1 ≤ θ)
    (hg0 : gg 0 = 0) (hg : ∀ n, (gg (n + 1) : ℝ) ≤ 3 * V * θ ^ n)
    (z1 : ℝ) (hz1 : 0 < z1) (hθz1 : θ * z1 < 1) (Nn : ℕ)
    (hN : 1 ≤ ∑ n ∈ range Nn, (gg n : ℝ) * z1 ^ n) :
    ∃ z, 0 < z ∧ z ≤ z1 ∧ HasSum (fun n => (gg n : ℝ) * z ^ n) 1 := by
  have hθ0 : 0 ≤ θ := by linarith
  set r := θ * z1 with hr
  have hr0 : 0 ≤ r := by positivity
  -- majorant sommable u n = g n z₁ⁿ
  have hsu : Summable (fun n => (gg n : ℝ) * z1 ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one hr0 hθz1).mul_left (3 * V * z1))
    calc (gg (n + 1) : ℝ) * z1 ^ (n + 1) ≤ 3 * V * θ ^ n * z1 ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hg n) (by positivity)
      _ = 3 * V * z1 * r ^ n := by rw [hr, mul_pow, pow_succ]; ring
  set G : ℝ → ℝ := fun z => ∑' n, (gg n : ℝ) * z ^ n with hG
  have hdom : ∀ n z, z ∈ Set.Icc 0 z1 → ‖(gg n : ℝ) * z ^ n‖ ≤ (gg n : ℝ) * z1 ^ n := by
    intro n z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hz.1; positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 n) (Nat.cast_nonneg _)
  have hcont : ContinuousOn G (Set.Icc 0 z1) :=
    continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow n)).continuousOn) hsu hdom
  have hG0 : G 0 = 0 := by
    simp only [hG]
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp [hg0]
  have hGz1 : 1 ≤ G z1 :=
    hN.trans (Summable.sum_le_tsum _ (fun i _ => by positivity) hsu)
  obtain ⟨z, hz, hGz⟩ := intermediate_value_Icc hz1.le hcont ⟨by rw [hG0]; norm_num, hGz1⟩
  have hz0 : z ≠ 0 := by rintro rfl; rw [hG0] at hGz; norm_num at hGz
  have hsz : Summable (fun n => (gg n : ℝ) * z ^ n) :=
    Summable.of_norm_bounded hsu (fun n => hdom n z hz)
  refine ⟨z, lt_of_le_of_ne hz.1 (Ne.symm hz0), hz.2, ?_⟩
  have := hsz.hasSum
  rwa [show ∑' n, (gg n : ℝ) * z ^ n = 1 from hGz] at this

/-- **R1.H1 abstrait, K4 réduit à un calcul fini** : une somme partielle
Σ_(n<N) g(n) z₁ⁿ ≥ 1 avec θ z₁ < 1, et g(a), g(a+1) > 0. -/
theorem limit_exists_fin (x : ℕ → ℕ) (σ : ℕ → S) (c : ℕ → ℕ) (hc0 : c 0 = 0)
    (hmono : StrictMono c)
    (hstep : ∀ m, c (m + 1) ≤ c m + 3) (hgrow : ∀ m, 1 ≤ m → m + 1 ≤ c m)
    (hK1 : ∀ M, ch (σ M) = (Ico (c M) (c (M + 1))).val.map σ)
    (h3 : ∀ s, Multiset.card (ch s) ≤ 3)
    (lenN oneN : S → ℕ) (hlen1 : ∀ s, 1 ≤ lenN s) (hone_le : ∀ s, oneN s ≤ lenN s)
    (hone_s0 : 0 < oneN s₀)
    (hcount : ∀ M, Nat.count (fun i => x i = 1) (∑ i ∈ range M, lenN (σ i)) =
      ∑ i ∈ range M, oneN (σ i))
    (V θ C z1 : ℝ) (hV : 0 ≤ V) (hθ1 : 1 ≤ θ) (hC : 0 ≤ C) (hz1 : 0 < z1) (hθz1 : θ * z1 < 1)
    (hK2 : ∀ ν n, (Multiset.card ((tau ch s₀)^[n] (({σ ν} : Multiset S).filter (· ≠ s₀))) : ℝ)
      ≤ V * θ ^ n)
    (hK2s : ∀ n, (Multiset.card ((tau ch s₀)^[n] {s₀}) : ℝ) ≤ V * θ ^ n)
    (hK3 : ∀ k i, i < c^[k] 1 → (lenN (σ i) : ℝ) ≤ C * ((k : ℝ) + 1) ^ 2)
    (hK3s : ∀ n v, v ∈ (tau ch s₀)^[n] {s₀} → (lenN v : ℝ) ≤ C * ((n : ℝ) + 1) ^ 2)
    (Nn : ℕ) (hG1 : 1 ≤ ∑ n ∈ range Nn, (g ch s₀ n : ℝ) * z1 ^ n)
    {a : ℕ} (ha : 1 ≤ a) (hga : 0 < g ch s₀ a) (hga1 : 0 < g ch s₀ (a + 1))
    (hK5 : ∃ k, 0 < b ch s₀ {σ 0} k) :
    ∃ m : ℝ, Tendsto (fun n => (Assembly.aPos x n : ℝ) / n) atTop (𝓝 m) := by
  have hgb : ∀ n, (g ch s₀ (n + 1) : ℝ) ≤ 3 * V * θ ^ n := fun n => by
    have h1 : (g ch s₀ (n + 1) : ℝ) ≤ 3 * (Multiset.card ((tau ch s₀)^[n] {s₀}) : ℝ) := by
      exact_mod_cast g_le ch s₀ h3 n
    have := hK2s n; linarith
  obtain ⟨z, hz0, hzz1, hp⟩ := exists_root (g ch s₀) V θ hV hθ1 (by simp [g]) hgb z1 hz1 hθz1
    Nn hG1
  have hθz : θ * z < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hzz1 (by linarith)) hθz1
  exact limit_exists' ch s₀ x σ c hc0 hmono hstep hgrow hK1 h3 lenN oneN hlen1 hone_le hone_s0
    hcount V θ C z hV hθ1 hC hz0 hθz hK2 hK2s hK3 hK3s hp ha hga hga1 hK5

end Glue


-- ===== Final.lean =====

/-!
# OEIS A289176 — branchement final : existence de lim a(n)/n (R1.H1)

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Paquet : `FixedPoint.lean TreeSeq.lean Blocks.lean Link.lean R2.lean Size.lean ViewsData.lean
CertDefs.lean Tree.lean Sound.lean Renewal.lean Assembly.lean Glue.lean Final.lean`.
Les contrôles finis entrent par `CertHyp` ; `Main.lean` les fournit (`Checks.lean`, `Certs.lean`).
-/

namespace OMA.S_oeis_a289176

open Filter Topology

theorem st1_eq : st1 = s1 := rfl

theorem chG_eq_chP (H : CertHyp) (k : ℕ) (x : Option State) (hx : x ∈ TreeSeq.gen chG none k) :
    chG x = chP x := by
  have hP := PT_gen H k x hx
  cases x with
  | none => rfl
  | some s =>
    simp only [PT] at hP
    simp only [chG, chP, hP.1, if_true]

theorem gen_eq (H : CertHyp) : ∀ k, TreeSeq.gen chG none k = TreeSeq.gen chP none k
  | 0 => rfl
  | k + 1 => by
    show (TreeSeq.gen chG none k).flatMap chG = (TreeSeq.gen chP none k).flatMap chP
    rw [List.flatMap_congr (fun x hx => chG_eq_chP H k x hx), gen_eq H k]

theorem sig_eq (H : CertHyp) (i : ℕ) : TreeSeq.sig chG none i = sx i := by
  simp only [TreeSeq.sig, sx, gen_eq H i]

theorem len_flat_word_ge : ∀ u : List Tok, u.length ≤ (u.flatMap word).length
  | [] => by simp
  | t :: u => by
    have ih := len_flat_word_ge u
    have ht : 1 ≤ (word t).length := by cases t <;> simp [word]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem lenS_pos (s : State) (hg : goodB s = true) : 1 ≤ lenS s := by
  obtain ⟨a, p, rs, e, -, -, -, -⟩ := alpha_good s hg
  have h1 := len_flat_word_ge s.1
  have h2 : 1 ≤ s.1.length := by
    rw [e, mkU]
    simp only [List.length_append, List.length_replicate, chainT_len, List.length_singleton]
    omega
  unfold lenS; omega

theorem lenO_sig (H : CertHyp) (i : ℕ) : lenO (TreeSeq.sig chG none i) = lenX (sx i) := by
  have hm := TreeSeq.sig_mem chG_root (chG_ne H) i
  have hP := PT_gen H i _ hm
  rw [← sig_eq H i]
  cases h : TreeSeq.sig chG none i with
  | none => rfl
  | some s =>
    rw [h] at hP
    simp only [PT] at hP
    have := lenS_pos s hP.1
    simp only [lenO, lenX, unitOf]
    unfold lenS at this ⊢
    omega

theorem limit_xfix (H : CertHyp) :
    ∃ m : ℝ, Tendsto (fun n => (Assembly.aPos xfix n : ℝ) / n) atTop (𝓝 m) := by
  have hr := chG_root
  have hne := chG_ne H
  have h3g : ∀ k, ∀ s ∈ TreeSeq.gen chG none k, (chG s).length ≤ 3 := fun _ s _ => chG_len H s
  obtain ⟨hc0, hmono, hstep, hgrow⟩ := TreeSeq.cnt_props hr hne h3g
  have hV : 0 ≤ Vbig := le_trans zero_le_one (le_trans (Vw_ge_one H none) (Vw_le none))
  obtain ⟨hga, hga1⟩ := ga_final H
  refine Glue.limit_exists_fin chM s0o xfix (TreeSeq.sig chG none) (TreeSeq.cnt chG none)
    hc0 hmono hstep hgrow ?_ ?_ lenO oneX ?_ ?_ ?_ ?_ Vbig (139 / 100) 1000 (7 / 10) hV
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (k3_final H) (k3s_final H)
    25 (k4_final H) (a := 9) (by norm_num) hga hga1 ⟨8, k5_final H⟩
  · intro M
    exact TreeSeq.ch_sig_multiset hr hne M
  · intro s
    simpa [chM] using chG_len H s
  · intro s
    cases s with
    | none => simp [lenO]
    | some s => simp [lenO]
  · intro s
    cases s with
    | none => decide
    | some s =>
      simp only [lenO, oneX, unitOf]
      have := List.count_le_length (a := 1) (l := s.1.flatMap word)
      unfold lenS; omega
  · decide
  · intro M
    have e1 : ∑ i ∈ Finset.range M, lenO (TreeSeq.sig chG none i) =
        ∑ i ∈ Finset.range M, lenX (sx i) :=
      Finset.sum_congr rfl (fun i _ => lenO_sig H i)
    have e2 : ∑ i ∈ Finset.range M, oneX (TreeSeq.sig chG none i) =
        ∑ i ∈ Finset.range M, oneX (sx i) :=
      Finset.sum_congr rfl (fun i _ => by rw [sig_eq H i])
    rw [e1, e2]
    exact hcount_x M
  · intro ν n
    refine k2_bound H _ ?_ n
    have := Multiset.card_le_card (Multiset.filter_le (· ≠ s0o) ({TreeSeq.sig chG none ν} : Multiset _))
    simpa using this
  · intro n
    exact k2_bound H _ (by simp) n

theorem fp_unique (x y : ℕ → ℕ) (hx : IsFixedPoint x) (hy : IsFixedPoint y) : x = y := by
  funext i
  obtain ⟨k, hk1, hk2⟩ := ((hx i).and (hy i)).exists
  exact Option.some.inj (hk1.symm.trans hk2)

/-- **R1.H1** sous les contrôles finis : pour tout point fixe x, a(n)/n converge. -/
theorem H1_of_cert (H : CertHyp) : ∀ x : ℕ → ℕ, IsFixedPoint x → ∃ m : ℝ,
    Tendsto (fun n : ℕ => (a x n : ℝ) / n) atTop (𝓝 m) := by
  intro x hx
  rw [fp_unique x xfix hx isFixedPoint_xfix]
  exact limit_xfix H

end OMA.S_oeis_a289176


-- ===== Main.lean =====

/-!
# OEIS A289176 — R1.H1 : la limite de a(n)/n existe

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Paquet complet (`scripts/lean_bundle.sh`) : `FixedPoint.lean TreeSeq.lean Blocks.lean Link.lean
R2.lean Size.lean ViewsData.lean Checks.lean CertDefs.lean Tree.lean Sound.lean Certs.lean
Renewal.lean Assembly.lean Glue.lean Final.lean Main.lean`. Journal : `scripts/main.log`.
-/

namespace OMA.S_oeis_a289176

open Filter Topology

/-- Tous les contrôles finis, vérifiés par le noyau (`decide +kernel`). -/
theorem certHyp : CertHyp where
  chk := chkV_all
  clos := closureG
  opt := optIdx_ok
  k2 := k2_ok
  wpos := wts_pos
  len3 := len3
  vs0i := vs0_idx
  i0lt := i0_lt
  good1 := good_st1
  good0 := good_s0
  optlen := optIdx_len.1
  k4 := k4_ok
  ga := ga_ok
  k5 := k5_ok
  sz := sz_ok
  ne := ne_ok

/-- **R1.H1** : pour tout point fixe x, a(n)/n a une limite. -/
theorem H1_holds : ∀ x : ℕ → ℕ, IsFixedPoint x → ∃ m : ℝ,
    Tendsto (fun n : ℕ => (a x n : ℝ) / n) atTop (𝓝 m) :=
  H1_of_cert certHyp

end OMA.S_oeis_a289176


-- ===== H2Data.lean =====

/-!
# OEIS A289176 — données de R1.H2 : poids de croissance sur les vues

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Généré par `scripts/h2_certs.py` (même ordre que `allV`). `wUp` : Σ_enfants ≤ (147/100)·poids ;
`wLo` : Σ_enfants ≥ (13/9)·poids.
-/

namespace OMA.S_oeis_a289176

def wUp : List ℕ :=
  [243744, 243744, 243744, 243744, 243744, 243744, 243744, 243744, 243744, 243744, 243744, 243744,
   400934, 359509, 362472, 359509, 359509, 425488, 366492, 244315, 234903, 234903, 234903, 256457,
   259888, 259888, 259888, 259888, 259888, 259888, 259888, 259888, 259888, 259888, 259888, 259888,
   259888, 259888, 259888, 259888, 754865, 696742, 697477, 697477, 697477, 697477, 697477, 697477,
   697477, 697477, 697477, 697477, 697477, 697477, 707996, 678100, 678100, 1413149, 1336519,
   1275623, 616664, 616664, 616664, 616664, 616664, 616664, 616664, 616664, 616664, 616664,
   616664, 616664, 830069, 746955, 740553, 740553, 740553, 757549, 746567, 770665, 757464, 757464,
   757464, 757464, 757464, 757464, 757464, 757464, 757464, 757464, 757464, 757464, 706184, 706184,
   706184, 706184, 706184, 706184, 706184, 706184, 706184, 706184, 706184, 706184, 687197, 687197,
   687197, 687197, 687197, 687197, 687197, 687197, 687197, 687197, 687197, 687197, 631062, 631062,
   631062, 631062, 631062, 631062, 631062, 631062, 631062, 631062, 631062, 631062, 645263, 645263,
   645263, 645263, 645263, 645263, 645263, 645263, 645263, 645263, 645263, 645263, 601209, 601209,
   601209, 601209, 601209, 601209, 601209, 601209, 601209, 601209, 601209, 601209, 1054729,
   1283497, 1096094, 942715, 1033031, 950027, 92126, 92126, 92126, 92126, 92126, 92126, 92126,
   92126, 92126, 92126, 92126, 92126, 299448, 259314, 184461, 186794, 186794, 186794, 186794,
   186794, 186794, 186794, 186794, 186794, 186794, 186794, 186794, 186794, 186794, 186794, 175813,
   175813, 175813, 175813, 175813, 175813, 175813, 175813, 175813, 175813, 175813, 175813, 353470,
   353470, 259069, 240772, 259069, 241003, 241003, 240772, 241003, 241003, 241003, 241003, 264044,
   224566, 224566, 224566, 224566, 224566, 224566, 224566, 224566, 224566, 224566, 224566, 224566,
   224566, 135484, 137071, 137071, 137071, 137071, 137071, 137071, 137071, 137071, 137071, 137071,
   137071, 137071, 137071, 137071, 129601, 129601, 129601, 129601, 129601, 129601, 129601, 129601,
   129601, 129601, 129601, 129601, 129601, 129601, 162766, 162766, 162766, 162766, 162766, 162766,
   162766, 162766, 162766, 162766, 162766, 162766, 162766, 98164, 98164, 98164, 98164, 98164,
   98164, 98164, 98164, 98164, 98164, 98164, 98164, 98164, 98164, 120725, 120725, 120725, 120725,
   120725, 120725, 120725, 120725, 120725, 120725, 120725, 120725, 76778, 76778, 76778, 76778,
   76778, 76778, 76778, 76778, 76778, 76778, 76778, 76778, 448955, 448955, 448955, 448955, 448955,
   448955, 448955, 448955, 448955, 448955, 448955, 448955, 523513, 483974, 483974, 484474, 484474,
   484474, 484474, 484474, 484474, 484474, 484474, 484474, 484474, 491630, 471293, 471293, 656277,
   574673, 513777, 518133, 513777, 513777, 517869, 534262, 525282, 525282, 525282, 525282, 525282,
   525282, 525282, 525282, 525282, 525282, 525282, 525282, 525282, 525282, 525282, 525282, 525282,
   525282, 490398, 490398, 490398, 490398, 490398, 490398, 490398, 490398, 490398, 490398, 490398,
   490398, 477481, 477481, 477481, 477481, 477481, 477481, 477481, 477481, 477481, 477481, 477481,
   477481, 477481, 439294, 439294, 439294, 439294, 439294, 439294, 439294, 439294, 439294, 439294,
   439294, 439294, 971326, 919196, 877771, 727503, 883127, 755642, 315411, 315411, 315411, 315411,
   315411, 315411, 315411, 315411, 315411, 315411, 315411, 315411, 315411, 504900, 610767, 524043,
   366132, 366132, 339234, 339574, 339234, 339574, 339574, 339574, 339574, 339574, 339574, 339574,
   344443, 330608, 330608, 362292, 373444, 367335, 367335, 367335, 367335, 367335, 367335, 367335,
   367335, 367335, 367335, 367335, 367335, 367335, 367335, 367335, 367335, 367335, 343604, 343604,
   343604, 343604, 343604, 343604, 343604, 343604, 343604, 343604, 343604, 343604, 334817, 334817,
   334817, 334817, 334817, 334817, 334817, 334817, 334817, 334817, 334817, 334817, 334817, 839009,
   839009, 847578, 783361, 847578, 771071, 770913, 783361, 771071, 770913, 771071, 771071,
   1119914, 1094951, 1009511, 1010590, 1010590, 1010590, 1010590, 1010590, 1010590, 1010590,
   1010590, 1010590, 1010590, 1010590, 1010590, 1010590, 1026054, 982107, 982107]

def wLo : List ℕ :=
  [121657, 121657, 121657, 121657, 121657, 121657, 121657, 121657, 121657, 121657, 121657, 121657,
   277423, 244556, 246814, 244556, 244556, 298657, 252425, 159228, 152352, 152352, 152352, 161775,
   163879, 163879, 163879, 163879, 163879, 163879, 163879, 163879, 163879, 163879, 163879, 163879,
   163879, 163879, 163879, 163879, 527170, 482586, 483063, 483063, 483063, 483063, 483063, 483063,
   483063, 483063, 483063, 483063, 483063, 483063, 484809, 463873, 463873, 1000000, 945496,
   897859, 370414, 370414, 370414, 370414, 370414, 370414, 370414, 370414, 370414, 370414, 370414,
   370414, 582786, 518485, 513741, 513741, 513741, 521693, 492562, 526511, 498967, 498967, 498967,
   498967, 498967, 498967, 498967, 498967, 498967, 498967, 498967, 498967, 468745, 468745, 468745,
   468745, 468745, 468745, 468745, 468745, 468745, 468745, 468745, 468745, 454277, 454277, 454277,
   454277, 454277, 454277, 454277, 454277, 454277, 454277, 454277, 454277, 417267, 417267, 417267,
   417267, 417267, 417267, 417267, 417267, 417267, 417267, 417267, 417267, 428327, 428327, 428327,
   428327, 428327, 428327, 428327, 428327, 428327, 428327, 428327, 428327, 397908, 397908, 397908,
   397908, 397908, 397908, 397908, 397908, 397908, 397908, 397908, 397908, 741585, 909329, 768567,
   661781, 725712, 661468, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 206058, 174160, 111616, 113068,
   113068, 113068, 113068, 113068, 113068, 113068, 113068, 113068, 113068, 113068, 113068, 113068,
   113068, 113068, 83937, 83937, 83937, 83937, 83937, 83937, 83937, 83937, 83937, 83937, 83937,
   83937, 243563, 243563, 173141, 158498, 173141, 158655, 158655, 158498, 158655, 158655, 158655,
   158655, 172925, 121657, 121657, 121657, 121657, 121657, 121657, 121657, 121657, 121657, 121657,
   121657, 121657, 121657, 77010, 78011, 78011, 78011, 78011, 78011, 78011, 78011, 78011, 78011,
   78011, 78011, 78011, 78011, 78011, 57912, 57912, 57912, 57912, 57912, 57912, 57912, 57912,
   57912, 57912, 57912, 57912, 57912, 57912, 83937, 83937, 83937, 83937, 83937, 83937, 83937,
   83937, 83937, 83937, 83937, 83937, 83937, 39956, 39956, 39956, 39956, 39956, 39956, 39956,
   39956, 39956, 39956, 39956, 39956, 39956, 39956, 57912, 57912, 57912, 57912, 57912, 57912,
   57912, 57912, 57912, 57912, 57912, 57912, 27568, 27568, 27568, 27568, 27568, 27568, 27568,
   27568, 27568, 27568, 27568, 27568, 255567, 255567, 255567, 255567, 255567, 255567, 255567,
   255567, 255567, 255567, 255567, 255567, 363720, 332960, 332960, 333289, 333289, 333289, 333289,
   333289, 333289, 333289, 333289, 333289, 333289, 334493, 320048, 320048, 456379, 402092, 354455,
   357728, 354455, 354455, 339843, 363266, 344262, 344262, 344262, 344262, 344262, 344262, 344262,
   344262, 344262, 344262, 344262, 344262, 344262, 344262, 344262, 344262, 344262, 344262, 323410,
   323410, 323410, 323410, 323410, 323410, 323410, 323410, 323410, 323410, 323410, 323410, 313428,
   313428, 313428, 313428, 313428, 313428, 313428, 313428, 313428, 313428, 313428, 313428, 313428,
   287893, 287893, 287893, 287893, 287893, 287893, 287893, 287893, 287893, 287893, 287893, 287893,
   689949, 652344, 619477, 511656, 627391, 530272, 176328, 176328, 176328, 176328, 176328, 176328,
   176328, 176328, 176328, 176328, 176328, 176328, 176328, 353016, 432868, 365861, 250948, 250948,
   229725, 229952, 229725, 229952, 229952, 229952, 229952, 229952, 229952, 229952, 230783, 220817,
   220817, 234474, 250635, 237523, 237523, 237523, 237523, 237523, 237523, 237523, 237523, 237523,
   237523, 237523, 237523, 237523, 237523, 237523, 237523, 237523, 223137, 223137, 223137, 223137,
   223137, 223137, 223137, 223137, 223137, 223137, 223137, 223137, 216249, 216249, 216249, 216249,
   216249, 216249, 216249, 216249, 216249, 216249, 216249, 216249, 216249, 592254, 592254, 595454,
   546866, 595454, 536872, 536764, 546866, 536872, 536764, 536872, 536872, 787600, 764070, 699452,
   700143, 700143, 700143, 700143, 700143, 700143, 700143, 700143, 700143, 700143, 700143, 700143,
   700143, 702673, 672329, 672329]

end OMA.S_oeis_a289176


-- ===== H2Certs.lean =====

/-!
# OEIS A289176 — certificats finis de R1.H2 (`decide +kernel`)

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.
-/

namespace OMA.S_oeis_a289176

theorem up_ok : ∀ i < allV.length, ∀ o ∈ optIdx.getD i [],
    100 * (o.map (fun j => wUp.getD j 0)).sum ≤ 147 * wUp.getD i 0 := by decide +kernel

theorem lo_ok : ∀ i < allV.length, ∀ o ∈ optIdx.getD i [],
    13 * wLo.getD i 0 ≤ 9 * (o.map (fun j => wLo.getD j 0)).sum := by decide +kernel

theorem up_pos : ∀ i < allV.length, 1 ≤ wUp.getD i 0 := by decide +kernel

theorem lo_st1 : 1 ≤ wLo.getD (vidx (alpha st1)) 0 := by decide +kernel

end OMA.S_oeis_a289176


-- ===== H2Tree.lean =====

/-!
# OEIS A289176 — R1.H2 : croissance des générations de l'arbre des unités

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

À compiler après `Sound.lean` et `H2Data.lean`. Avec des poids entiers sur les vues (`wUp`,
`wLo`), la longueur r k du mot de la génération k vérifie
c·(13/9)^k ≤ r k ≤ C·(k+1)²·(147/100)^k.
-/

namespace OMA.S_oeis_a289176

/-- Contrôles finis de R1.H2 (fournis par `H2Certs.lean`). -/
structure H2Hyp : Prop where
  up : ∀ i < allV.length, ∀ o ∈ optIdx.getD i [],
    100 * (o.map (fun j => wUp.getD j 0)).sum ≤ 147 * wUp.getD i 0
  lo : ∀ i < allV.length, ∀ o ∈ optIdx.getD i [],
    13 * wLo.getD i 0 ≤ 9 * (o.map (fun j => wLo.getD j 0)).sum
  upos : ∀ i < allV.length, 1 ≤ wUp.getD i 0
  lost1 : 1 ≤ wLo.getD (vidx (alpha st1)) 0

noncomputable def Vu : Option State → ℝ
  | none => 3 * (wUp.getD (vidx (alpha st1)) 0 : ℝ)
  | some s => if goodB s then (wUp.getD (vidx (alpha s)) 0 : ℝ) else 1

noncomputable def Wl : Option State → ℝ
  | none => 2 * (wLo.getD (vidx (alpha st1)) 0 : ℝ)
  | some s => if goodB s then (wLo.getD (vidx (alpha s)) 0 : ℝ) else 0

theorem sum_cast_map (l : List ℕ) (w : List ℕ) :
    ((l.map (fun j => (w.getD j 0 : ℝ))).sum) = (((l.map (fun j => w.getD j 0)).sum : ℕ) : ℝ) := by
  rw [Nat.cast_list_sum, List.map_map]; rfl

theorem up_step (H : CertHyp) (H2 : H2Hyp) (x : Option State) :
    ((chG x).map Vu).sum ≤ (147 / 100 : ℝ) * Vu x := by
  cases x with
  | none =>
    simp only [chG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Vu, H.good1, if_true]
    have : (0 : ℝ) ≤ (wUp.getD (vidx (alpha st1)) 0 : ℝ) := by positivity
    linarith
  | some s =>
    simp only [chG]
    by_cases hs : goodB s = true
    · rw [if_pos hs]
      obtain ⟨hv, hk⟩ := kids_idx H s hs
      have hgood := (good_children H.chk H.clos s hs).2.2
      have e : ((children s).map some).map Vu =
          ((children s).map (fun c => vidx (alpha c))).map (fun j => (wUp.getD j 0 : ℝ)) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro c hc
        simp [Vu, hgood c hc]
      rw [e, sum_cast_map]
      have h1 := H2.up _ (vidx_lt hv) _ hk
      simp only [Vu, hs, if_true]
      have : (100 : ℝ) * ((((children s).map (fun c => vidx (alpha c))).map
          (fun j => wUp.getD j 0)).sum : ℕ) ≤ 147 * (wUp.getD (vidx (alpha s)) 0 : ℝ) := by
        exact_mod_cast h1
      linarith
    · rw [if_neg hs]
      simp only [List.map_nil, List.sum_nil, Vu, hs]
      norm_num

theorem lo_step (H : CertHyp) (H2 : H2Hyp) (x : Option State) :
    (13 / 9 : ℝ) * Wl x ≤ ((chG x).map Wl).sum := by
  cases x with
  | none =>
    simp only [chG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Wl, H.good1, if_true]
    have : (0 : ℝ) ≤ (wLo.getD (vidx (alpha st1)) 0 : ℝ) := by positivity
    linarith
  | some s =>
    simp only [chG]
    by_cases hs : goodB s = true
    · rw [if_pos hs]
      obtain ⟨hv, hk⟩ := kids_idx H s hs
      have hgood := (good_children H.chk H.clos s hs).2.2
      have e : ((children s).map some).map Wl =
          ((children s).map (fun c => vidx (alpha c))).map (fun j => (wLo.getD j 0 : ℝ)) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro c hc
        simp [Wl, hgood c hc]
      rw [e, sum_cast_map]
      have h1 := H2.lo _ (vidx_lt hv) _ hk
      simp only [Wl, hs, if_true]
      have : (13 : ℝ) * (wLo.getD (vidx (alpha s)) 0 : ℝ) ≤ 9 * ((((children s).map
          (fun c => vidx (alpha c))).map (fun j => wLo.getD j 0)).sum : ℕ) := by
        exact_mod_cast h1
      linarith
    · rw [if_neg hs]
      simp only [List.map_nil, List.sum_nil, Wl, hs]
      norm_num

theorem sum_flatMap {α : Type*} (L : List α) (ch : α → List α) (f : α → ℝ) :
    ((L.flatMap ch).map f).sum = (L.map (fun x => ((ch x).map f).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

def genG (k : ℕ) : List (Option State) := TreeSeq.gen chG none k

theorem genG_succ (k : ℕ) : genG (k + 1) = (genG k).flatMap chG := rfl

theorem Vu_sum_le (H : CertHyp) (H2 : H2Hyp) : ∀ k,
    ((genG k).map Vu).sum ≤ (147 / 100 : ℝ) ^ k * Vu none
  | 0 => by simp [genG, TreeSeq.gen]
  | k + 1 => by
    rw [genG_succ, sum_flatMap, pow_succ]
    calc ((genG k).map (fun x => ((chG x).map Vu).sum)).sum
        ≤ ((genG k).map (fun x => (147 / 100 : ℝ) * Vu x)).sum :=
          List.sum_le_sum (fun x _ => up_step H H2 x)
      _ = (147 / 100 : ℝ) * ((genG k).map Vu).sum := by rw [List.sum_map_mul_left]
      _ ≤ (147 / 100 : ℝ) * ((147 / 100 : ℝ) ^ k * Vu none) := by
          gcongr; exact Vu_sum_le H H2 k
      _ = _ := by ring

theorem Wl_sum_ge (H : CertHyp) (H2 : H2Hyp) : ∀ k,
    (13 / 9 : ℝ) ^ k * Wl none ≤ ((genG k).map Wl).sum
  | 0 => by simp [genG, TreeSeq.gen]
  | k + 1 => by
    rw [genG_succ, sum_flatMap, pow_succ]
    calc (13 / 9 : ℝ) ^ k * (13 / 9) * Wl none
        = (13 / 9 : ℝ) * ((13 / 9 : ℝ) ^ k * Wl none) := by ring
      _ ≤ (13 / 9 : ℝ) * ((genG k).map Wl).sum := by
          gcongr; exact Wl_sum_ge H H2 k
      _ = ((genG k).map (fun x => (13 / 9 : ℝ) * Wl x)).sum := by rw [List.sum_map_mul_left]
      _ ≤ ((genG k).map (fun x => ((chG x).map Wl).sum)).sum :=
          List.sum_le_sum (fun x _ => lo_step H H2 x)

/-- Longueur (en lettres) du mot de la génération k. -/
def rG (k : ℕ) : ℕ := ((genG k).map lenO).sum

theorem rG_cast (k : ℕ) : (rG k : ℝ) = ((genG k).map (fun x => (lenO x : ℝ))).sum := by
  unfold rG; rw [Nat.cast_list_sum, List.map_map]; rfl

theorem Vu_ge_one (H : CertHyp) (H2 : H2Hyp) (x : Option State) : 1 ≤ Vu x := by
  obtain ⟨_, _, _, _, _, _, hv1⟩ := good_spec st1 H.good1
  have h1 := H2.upos _ (vidx_lt hv1)
  cases x with
  | none =>
    simp only [Vu]
    have : (1 : ℝ) ≤ (wUp.getD (vidx (alpha st1)) 0 : ℝ) := by exact_mod_cast h1
    linarith
  | some s =>
    simp only [Vu]
    split_ifs with hs
    · obtain ⟨_, _, _, _, _, _, hv⟩ := good_spec s hs
      exact_mod_cast H2.upos _ (vidx_lt hv)
    · exact le_rfl

theorem rG_le (H : CertHyp) (H2 : H2Hyp) (k : ℕ) :
    (rG k : ℝ) ≤ 1000 * ((k : ℝ) + 1) ^ 2 * ((147 / 100 : ℝ) ^ k * Vu none) := by
  have hb : ∀ x ∈ genG k, (lenO x : ℝ) ≤ 1000 * ((k : ℝ) + 1) ^ 2 * Vu x := by
    intro x hx
    have h1 : (lenO x : ℝ) ≤ 1000 * ((k : ℝ) + 1) ^ 2 := by
      exact_mod_cast lenO_le H k x (PT_gen H k x hx)
    have h2 := Vu_ge_one H H2 x
    have h3 : (0 : ℝ) ≤ 1000 * ((k : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  rw [rG_cast]
  calc ((genG k).map (fun x => (lenO x : ℝ))).sum
      ≤ ((genG k).map (fun x => 1000 * ((k : ℝ) + 1) ^ 2 * Vu x)).sum := List.sum_le_sum hb
    _ = 1000 * ((k : ℝ) + 1) ^ 2 * ((genG k).map Vu).sum := by rw [List.sum_map_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Vu_sum_le H H2 k) (by positivity)

noncomputable def Wbig : ℝ := 2 * (wLo.sum : ℝ) + 1

theorem Wl_le (x : Option State) : Wl x ≤ Wbig := by
  have h0 : (0 : ℝ) ≤ wLo.sum := Nat.cast_nonneg _
  cases x with
  | none =>
    simp only [Wl, Wbig]
    have : (wLo.getD (vidx (alpha st1)) 0 : ℝ) ≤ wLo.sum := by exact_mod_cast getD_le_sum _ _
    linarith
  | some s =>
    simp only [Wl, Wbig]
    split_ifs
    · have : (wLo.getD (vidx (alpha s)) 0 : ℝ) ≤ wLo.sum := by exact_mod_cast getD_le_sum _ _
      linarith
    · linarith

theorem lenO_ge_one (x : Option State) : 1 ≤ lenO x := by
  cases x with
  | none => simp [lenO]
  | some s => simp [lenO]

theorem rG_ge (H : CertHyp) (H2 : H2Hyp) (k : ℕ) :
    (13 / 9 : ℝ) ^ k * Wl none ≤ Wbig * (rG k : ℝ) := by
  have hb : ∀ x ∈ genG k, Wl x ≤ Wbig * (lenO x : ℝ) := by
    intro x _
    have h1 : (1 : ℝ) ≤ lenO x := by exact_mod_cast lenO_ge_one x
    have h2 := Wl_le x
    have h3 : 0 ≤ Wbig := by
      have := Wl_le none
      have e : Wl none = 2 * (wLo.getD (vidx (alpha st1)) 0 : ℝ) := rfl
      have h4 : (0 : ℝ) ≤ Wl none := by rw [e]; exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      linarith
    nlinarith
  refine le_trans (Wl_sum_ge H H2 k) ?_
  rw [rG_cast]
  calc ((genG k).map Wl).sum ≤ ((genG k).map (fun x => Wbig * (lenO x : ℝ))).sum :=
        List.sum_le_sum hb
    _ = _ := by rw [List.sum_map_mul_left]

theorem Wl_none_pos (H2 : H2Hyp) : 0 < Wl none := by
  have e : Wl none = 2 * (wLo.getD (vidx (alpha st1)) 0 : ℝ) := rfl
  rw [e]
  have : (1 : ℝ) ≤ (wLo.getD (vidx (alpha st1)) 0 : ℝ) := by exact_mod_cast H2.lost1
  linarith

end OMA.S_oeis_a289176


-- ===== H2Link.lean =====

/-!
# OEIS A289176 — R1.H2 : de l'arbre au préfixe de x

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

À compiler après `Final.lean` et `H2Tree.lean`. Le mot de la génération k est le préfixe
`Yw M_k` de x, et sa longueur R k = rG k vérifie R(k+1) = 2 R k − #1 + O(1).
-/

namespace OMA.S_oeis_a289176

theorem list_range_map {α : Type*} (L : List α) (f : ℕ → α)
    (h : ∀ i < L.length, L[i]? = some (f i)) : L = (List.range L.length).map f := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L.length
  · rw [h i hi, List.getElem?_map, List.getElem?_range hi]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem list_sum_range (M : ℕ) (f : ℕ → ℕ) :
    ((List.range M).map f).sum = ∑ i ∈ Finset.range M, f i := by
  induction M with
  | zero => simp
  | succ M ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- Nombre de sommets de la génération k. -/
def MG (k : ℕ) : ℕ := (genG k).length

theorem rG_Yw (H : CertHyp) (k : ℕ) : rG k = (Yw (MG k)).length := by
  have hL := list_range_map (genG k) (TreeSeq.sig chG none)
    (TreeSeq.gen_getElem? chG_root (chG_ne H) k)
  unfold rG
  rw [hL, List.map_map, ← sum_lenX, ← list_sum_range]
  show ((List.range (genG k).length).map (lenO ∘ TreeSeq.sig chG none)).sum =
    ((List.range (genG k).length).map (fun i => lenX (sx i))).sum
  congr 1
  apply List.map_congr_left
  intro i _
  exact lenO_sig H i

theorem MG_succ (H : CertHyp) (k : ℕ) : MG (k + 1) = cx (MG k) := by
  unfold MG genG
  rw [gen_eq H, gen_eq H]
  have h := TreeSeq.len_take_flatMap (TreeSeq.gen chP none k)
    (TreeSeq.gen_getElem? chP_root chP_ne_nil k) _ le_rfl
  rw [List.take_length] at h
  exact h

theorem MG_pos (k : ℕ) : 1 ≤ MG k := by
  obtain ⟨t, ht⟩ := TreeSeq.gen_head (ch := chG) (r := none) ⟨[some st1], rfl⟩ k
  unfold MG genG; rw [ht]; simp

theorem step_len_le : ∀ {u : List ℕ}, (∀ a ∈ u, a ≤ 1) →
    (step u).length ≤ u.length + u.count 0 := by
  intro u
  induction u using step.induct with
  | case1 t ih =>
    intro h; have := ih (fun b hb => h b (by simp [hb])); simp [step]; omega
  | case2 t ih =>
    intro h; have := ih (fun b hb => h b (by simp [hb])); simp [step]; omega
  | case3 t ih =>
    intro h; have := ih (fun b hb => h b (by simp [hb])); simp [step]; omega
  | case4 x t h1 h2 h3 ih =>
    intro h
    have hx : x ≤ 1 := h x (by simp)
    cases t with
    | nil =>
      have : step [x] = [x] := by rcases x with _ | _ | x <;> rfl
      rw [this]; simp
    | cons y t' =>
      have hy : y ≤ 1 := h y (by simp)
      have g1 : ¬ (x = 0 ∧ y = 0) := fun h => h1 t' h.1 (by rw [h.2])
      have g2 : ¬ (x = 0 ∧ y = 1) := fun h => h2 t' h.1 (by rw [h.2])
      have g3 : ¬ (x = 1 ∧ y = 0) := fun h => h3 t' h.1 (by rw [h.2])
      have hx1 : x = 1 := by omega
      subst hx1
      rw [step_cons_cons 1 y t' g1 g2 g3]
      have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have hc : List.count 0 (1 :: y :: t') = List.count 0 (y :: t') := by simp
      rw [hc]
      simp only [List.length_cons] at this ⊢
      omega
  | case5 => intro _; simp [step]

theorem xfix_le (i : ℕ) : xfix i ≤ 1 := by
  unfold xfix
  rw [List.getD_eq_getElem?_getD]
  cases h : (pre i)[i]? with
  | none => simp
  | some v => exact pre_binary i v (List.mem_of_getElem? h)

theorem Yw_binary (M : ℕ) : ∀ a ∈ Yw M, a ≤ 1 := by
  intro a ha
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem ha
  have := Yw_xfix M i hi
  rw [List.getElem?_eq_getElem hi, e] at this
  rw [Option.some.inj this]; exact xfix_le i

theorem count01 : ∀ u : List ℕ, (∀ a ∈ u, a ≤ 1) → u.count 0 + u.count 1 = u.length
  | [], _ => by simp
  | a :: u, h => by
    have ih := count01 u (fun b hb => h b (by simp [hb]))
    have ha : a ≤ 1 := h a (by simp)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
      simp [List.count_cons] <;> omega

/-- Nombre de 1 dans le préfixe de longueur n de x. -/
noncomputable def OG (n : ℕ) : ℕ := Nat.count (fun i => xfix i = 1) n

theorem OG_Yw (M : ℕ) : (Yw M).count 1 = OG (Yw M).length := by
  unfold OG
  rw [count_of_prefix xfix (Yw M) (fun i hi => Yw_xfix M i hi) _ le_rfl, List.take_length]

/-- **Récurrence des longueurs** : R(k+1) = 2 R k − O k + e, −1 ≤ e ≤ 2. -/
theorem rec_bounds (H : CertHyp) (k : ℕ) :
    OG (rG k) ≤ rG k ∧ 2 * rG k ≤ rG (k + 1) + OG (rG k) + 1 ∧
      rG (k + 1) + OG (rG k) ≤ 2 * rG k + 2 := by
  rw [rG_Yw H, rG_Yw H, MG_succ H, Yw_cx_eq _ (MG_pos k), ← step_Yw]
  have hb := Yw_binary (MG k)
  have h01 := count01 (Yw (MG k)) hb
  have hO := OG_Yw (MG k)
  have hs1 := length_step hb
  have hs2 := step_len_le hb
  have ht : (((unitOf (sx (MG k))).flatMap sigma).take (entry (unitOf (sx (MG k))))).length ≤ 2 := by
    rw [List.length_take]
    have : entry (unitOf (sx (MG k))) ≤ 2 := by unfold entry; split <;> omega
    omega
  rw [List.length_append]
  rw [← hO]
  refine ⟨by omega, by omega, by omega⟩

end OMA.S_oeis_a289176


-- ===== H2Main.lean =====

/-!
# OEIS A289176 — R1.H2 : la limite m est dans [1,8 ; 1,9)

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

À compiler après `H2Link.lean`. Si a(n)/n → m, alors R k / #1(R k) → m (R k = longueur de la
génération k), donc R(k+1)/R k → 2 − 1/m ; les bornes c (13/9)^k ≤ R k ≤ C k² (147/100)^k
donnent 13/9 ≤ 2 − 1/m ≤ 147/100, d'où 9/5 ≤ m < 19/10.
-/

namespace OMA.S_oeis_a289176

open Filter Topology

/-- Une suite positive ne peut pas croître eventuellement d'un facteur b tout en restant
eventuellement ≤ C a^k avec a < b. -/
theorem grow_contra (R : ℕ → ℝ) (a b C : ℝ) (ha : 0 < a) (hab : a < b) (hpos : ∀ k, 0 < R k)
    (hup : ∀ᶠ k in atTop, R k ≤ C * a ^ k) (hrat : ∀ᶠ k in atTop, b * R k ≤ R (k + 1)) : False := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hup.and hrat)
  have hb : 0 < b := ha.trans hab
  have hgrow : ∀ j, b ^ j * R K ≤ R (K + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (hK (K + j) (by omega)).2
      calc b ^ (j + 1) * R K = b * (b ^ j * R K) := by ring
        _ ≤ b * R (K + j) := by gcongr
        _ ≤ R (K + j + 1) := this
  have hba : 1 < b / a := by rw [lt_div_iff₀ ha]; linarith
  have ht := tendsto_pow_atTop_atTop_of_one_lt hba
  have hRK := hpos K
  obtain ⟨j, hj⟩ := (ht.eventually_gt_atTop (C * a ^ K / R K)).exists
  have h1 := hgrow j
  have h2 := (hK (K + j) (by omega)).1
  have hak : 0 < a ^ K := pow_pos ha K
  have haj : 0 < a ^ j := pow_pos ha j
  rw [div_pow, lt_div_iff₀ haj, div_mul_eq_mul_div, div_lt_iff₀ hRK] at hj
  rw [pow_add] at h2
  nlinarith

theorem tendsto_count_atTop (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun k => OG (N k)) atTop atTop := by
  have hinf : (setOf fun i => xfix i = 1).Infinite := xfix_ones_infinite
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_atTop.1 hN (Nat.nth (fun i => xfix i = 1) b + 1)] with k hk
  have h1 : OG (Nat.nth (fun i => xfix i = 1) b + 1) = b + 1 := by
    unfold OG
    rw [Nat.count_succ, Nat.count_nth_of_infinite hinf,
      if_pos (Nat.nth_mem_of_infinite hinf _)]
  have h2 : OG (Nat.nth (fun i => xfix i = 1) b + 1) ≤ OG (N k) :=
    Nat.count_monotone _ hk
  omega

/-- Si a(n)/n → m, alors N / #1(N) → m le long de toute suite N → ∞. -/
theorem ratio_lim (m : ℝ) (hT : Tendsto (fun n : ℕ => (a xfix n : ℝ) / n) atTop (𝓝 m))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun k => (N k : ℝ) / OG (N k)) atTop (𝓝 m) := by
  have hinf : (setOf fun i => xfix i = 1).Infinite := xfix_ones_infinite
  set c := fun k => OG (N k) with hcdef
  have hc : Tendsto c atTop atTop := tendsto_count_atTop N hN
  have hlo := hT.comp hc
  have hup1 := (hT.comp (tendsto_add_atTop_nat 1)).comp hc
  have hcr : Tendsto (fun k => ((c k : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hc
  have hq : Tendsto (fun k => (1 : ℝ) + 1 / (c k : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hcr)
  have hup := hup1.mul hq
  rw [add_zero, mul_one] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [tendsto_atTop.1 hc 1] with k hk
    simp only [Function.comp]
    have hpos : (0 : ℝ) < c k := by exact_mod_cast hk
    have h1 : a xfix (c k) ≤ N k := by
      unfold a
      have : Nat.nth (fun i => xfix i = 1) (c k - 1) < N k :=
        Nat.nth_lt_of_lt_count (by have h' : c k - 1 < c k := by omega
                                   exact h')
      omega
    have : (a xfix (c k) : ℝ) ≤ N k := by exact_mod_cast h1
    exact div_le_div_of_nonneg_right this hpos.le
  · filter_upwards [tendsto_atTop.1 hc 1] with k hk
    simp only [Function.comp]
    have hpos : (0 : ℝ) < c k := by exact_mod_cast hk
    have h1 : N k ≤ a xfix (c k + 1) := by
      unfold a
      have := Nat.le_nth_count hinf (N k)
      simp only [Nat.add_sub_cancel]
      simp only [hcdef, OG] at this ⊢
      omega
    have h2 : (N k : ℝ) ≤ a xfix (c k + 1) := by exact_mod_cast h1
    have hpos1 : (0 : ℝ) < (c k : ℝ) + 1 := by linarith
    have e : (a xfix (c k + 1) : ℝ) / ((c k + 1 : ℕ) : ℝ) * (1 + 1 / (c k : ℝ)) =
        (a xfix (c k + 1) : ℝ) / c k := by
      push_cast
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right h2 hpos.le

theorem m_ge_one (m : ℝ) (hT : Tendsto (fun n : ℕ => (a xfix n : ℝ) / n) atTop (𝓝 m)) :
    1 ≤ m := by
  refine ge_of_tendsto hT ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle : (n : ℝ) ≤ a xfix n := by exact_mod_cast le_a xfix xfix_ones_infinite n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hpos]; linarith

/-- **Cœur de R1.H2.** -/
theorem H2_core (H : CertHyp) (H2 : H2Hyp) (m : ℝ)
    (hT : Tendsto (fun n : ℕ => (a xfix n : ℝ) / n) atTop (𝓝 m)) :
    18 / 10 ≤ m ∧ m < 19 / 10 := by
  set R : ℕ → ℝ := fun k => (rG k : ℝ) with hR
  have hW0 := Wl_none_pos H2
  have hWb : 0 < Wbig := by
    have := rG_ge H H2 0
    simp only [pow_zero, one_mul] at this
    by_contra hc
    push_neg at hc
    have : Wbig * (rG 0 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg _)
    linarith
  have hlow : ∀ k, (13 / 9 : ℝ) ^ k * (Wl none / Wbig) ≤ R k := by
    intro k
    have := rG_ge H H2 k
    rw [mul_div_assoc', div_le_iff₀ hWb]; linarith
  have hpos : ∀ k, 0 < R k := fun k =>
    lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) k) (div_pos hW0 hWb)) (hlow k)
  have hRtop : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono hlow ?_
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 13 / 9)).atTop_mul_const
      (div_pos hW0 hWb)
  have hNtop : Tendsto rG atTop atTop := tendsto_natCast_atTop_iff.mp hRtop
  have hm1 := m_ge_one m hT
  have hm0 : 0 < m := by linarith
  -- ρ_k = #1 / R → 1/m
  have hrat := ratio_lim m hT rG hNtop
  have hrho : Tendsto (fun k => (OG (rG k) : ℝ) / R k) atTop (𝓝 m⁻¹) := by
    have := hrat.inv₀ hm0.ne'
    refine this.congr' (Eventually.of_forall fun k => ?_)
    simp only [hR, inv_div]
  have hinvR : Tendsto (fun k => 1 / R k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hRtop
  -- q_k = R(k+1)/R k → L = 2 − 1/m
  set L := 2 - m⁻¹ with hL
  have hlo' : Tendsto (fun k => 2 - (OG (rG k) : ℝ) / R k - 1 / R k) atTop (𝓝 (2 - m⁻¹ - 0)) :=
    (tendsto_const_nhds.sub hrho).sub hinvR
  have hhi' : Tendsto (fun k => 2 - (OG (rG k) : ℝ) / R k + 2 * (1 / R k)) atTop
      (𝓝 (2 - m⁻¹ + 2 * 0)) := (tendsto_const_nhds.sub hrho).add (hinvR.const_mul 2)
  rw [sub_zero] at hlo'
  rw [mul_zero, add_zero] at hhi'
  have hq : Tendsto (fun k => R (k + 1) / R k) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo' hhi' (fun k => ?_) (fun k => ?_)
    · obtain ⟨-, h2, -⟩ := rec_bounds H k
      have h2' : 2 * R k ≤ R (k + 1) + (OG (rG k) : ℝ) + 1 := by simp only [hR]; exact_mod_cast h2
      have hp := hpos k
      simp only
      rw [le_div_iff₀ hp]
      have e : (2 - (OG (rG k) : ℝ) / R k - 1 / R k) * R k = 2 * R k - OG (rG k) - 1 := by
        field_simp
      rw [e]; linarith
    · obtain ⟨-, -, h3⟩ := rec_bounds H k
      have h3' : R (k + 1) + (OG (rG k) : ℝ) ≤ 2 * R k + 2 := by simp only [hR]; exact_mod_cast h3
      have hp := hpos k
      simp only
      rw [div_le_iff₀ hp]
      have e : (2 - (OG (rG k) : ℝ) / R k + 2 * (1 / R k)) * R k = 2 * R k - OG (rG k) + 2 := by
        field_simp
      rw [e]; linarith
  -- borne basse : L ≥ 13/9
  have hLlo : 13 / 9 ≤ L := by
    by_contra hc
    push_neg at hc
    set b := (L + 13 / 9) / 2
    have hb : L < b := by simp only [b]; linarith
    have hbpos : 0 < b := by
      have : 0 ≤ L := ge_of_tendsto' hq (fun k => (div_pos (hpos (k + 1)) (hpos k)).le)
      simp only [b]; linarith
    have hev : ∀ᶠ k in atTop, R (k + 1) / R k ≤ b := hq.eventually (ge_mem_nhds hb)
    refine grow_contra (fun k => 1 / R k) (9 / 13) (1 / b) (Wbig / Wl none) (by norm_num)
      ?_ (fun k => one_div_pos.mpr (hpos k)) ?_ ?_
    · rw [lt_div_iff₀ hbpos]; simp only [b]; linarith
    · refine Eventually.of_forall fun k => ?_
      have hl := hlow k
      have hq0 : 0 < (13 / 9 : ℝ) ^ k * (Wl none / Wbig) :=
        mul_pos (pow_pos (by norm_num) k) (div_pos hW0 hWb)
      have e : 1 / ((13 / 9 : ℝ) ^ k * (Wl none / Wbig)) = Wbig / Wl none * (9 / 13 : ℝ) ^ k := by
        rw [show (9 / 13 : ℝ) = (13 / 9)⁻¹ by norm_num, inv_pow]
        field_simp
      rw [← e]
      exact one_div_le_one_div_of_le hq0 hl
    · filter_upwards [hev] with k hk
      have hp := hpos k
      have hp1 := hpos (k + 1)
      rw [div_le_iff₀ hp] at hk
      rw [div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le hp1 hk
  -- borne haute : L ≤ 147/100
  have hLhi : L ≤ 147 / 100 := by
    by_contra hc
    push_neg at hc
    set b := (L + 147 / 100) / 2
    set a' := (147 / 100 + b) / 2
    have hba : a' < b := by simp only [a', b]; linarith
    have ha' : 147 / 100 < a' := by simp only [a', b]; linarith
    have hev : ∀ᶠ k in atTop, b ≤ R (k + 1) / R k := hq.eventually (le_mem_nhds (by simp only [b]; linarith))
    have hr : |(147 / 100 : ℝ) / a'| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one (by linarith)]; exact ha'
    have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr).comp (tendsto_add_atTop_nat 1)
    have hev2 : ∀ᶠ k in atTop, ((k + 1 : ℕ) : ℝ) ^ 2 * ((147 / 100 : ℝ) / a') ^ (k + 1) ≤ 1 :=
      ht.eventually (ge_mem_nhds (by norm_num))
    refine grow_contra R a' b (1000 * Vu none * (a' / (147 / 100))) (by linarith) hba hpos ?_ ?_
    · filter_upwards [hev2] with k hk
      have h1 := rG_le H H2 k
      have hV := Vu_ge_one H H2 none
      have hapos : 0 < a' := by linarith
      push_cast at hk
      rw [div_pow] at hk
      have hap : 0 < a' ^ (k + 1) := pow_pos hapos _
      rw [mul_div_assoc', div_le_one hap] at hk
      calc R k ≤ 1000 * ((k : ℝ) + 1) ^ 2 * ((147 / 100 : ℝ) ^ k * Vu none) := h1
        _ = 1000 * Vu none / (147 / 100) * (((k : ℝ) + 1) ^ 2 * (147 / 100 : ℝ) ^ (k + 1)) := by
          rw [pow_succ]; first | (field_simp; ring) | field_simp
        _ ≤ 1000 * Vu none / (147 / 100) * a' ^ (k + 1) := by gcongr
        _ = 1000 * Vu none * (a' / (147 / 100)) * a' ^ k := by
          rw [pow_succ]; first | (field_simp; ring) | field_simp
    · filter_upwards [hev] with k hk
      have hp := hpos k
      rw [le_div_iff₀ hp] at hk
      exact hk
  -- conclusion
  have hminv : m⁻¹ = 2 - L := by simp only [hL]; ring
  constructor
  · have : m⁻¹ ≤ 5 / 9 := by rw [hminv]; linarith
    rw [inv_le_comm₀ hm0 (by norm_num)] at this
    linarith
  · have : 53 / 100 ≤ m⁻¹ := by rw [hminv]; linarith
    rw [le_inv_comm₀ (by norm_num) hm0] at this
    linarith

end OMA.S_oeis_a289176


-- ===== H2Final.lean =====

/-!
# OEIS A289176 — R1.H2 : toute limite de a(n)/n est dans [1,8 ; 1,9)

Youssef BERHAYLA (@Youssef000299), avec l'assistance de claude-code.

Paquet complet : celui de `Main.lean`, puis `H2Data.lean H2Certs.lean H2Tree.lean H2Link.lean
H2Main.lean H2Final.lean`. Journal : `scripts/h2final.log`.
-/

namespace OMA.S_oeis_a289176

open Filter Topology

theorem h2Hyp : H2Hyp where
  up := up_ok
  lo := lo_ok
  upos := up_pos
  lost1 := lo_st1

/-- **R1.H2.** -/
theorem H2_holds : ∀ (x : ℕ → ℕ) (m : ℝ), IsFixedPoint x →
    Tendsto (fun n : ℕ => (a x n : ℝ) / n) atTop (nhds m) →
    (18 : ℝ) / 10 ≤ m ∧ m < (19 : ℝ) / 10 := by
  intro x m hx hT
  rw [fp_unique x xfix hx isFixedPoint_xfix] at hT
  exact H2_core certHyp h2Hyp m hT

end OMA.S_oeis_a289176

namespace OMA.S_oeis_a289176

open Filter Topology

/-- **A289176 entier** (énoncé `main` du site) : point fixe, limite m ∈ [1,8 ; 1,9), et
−2 < m − a(n)/n < 1 pour tout n ≥ 1. -/
theorem full_main : ∃ x : ℕ → ℕ, IsFixedPoint x ∧ ∃ m : ℝ, (18 : ℝ) / 10 ≤ m ∧ m < (19 : ℝ) / 10 ∧
    Filter.Tendsto (fun n : ℕ => (a x n : ℝ) / n) Filter.atTop (nhds m) ∧
    ∀ n : ℕ, 1 ≤ n → -2 < m - (a x n : ℝ) / n ∧ m - (a x n : ℝ) / n < 1 := by
  obtain ⟨m, hm⟩ := H1_holds xfix isFixedPoint_xfix
  obtain ⟨h1, h2⟩ := H2_holds xfix m isFixedPoint_xfix hm
  exact ⟨xfix, isFixedPoint_xfix, m, h1, h2, hm, fun n hn =>
    ⟨xfix_lower_bound m (by linarith) n hn, xfix_upper_bound m (by linarith) n hn⟩⟩

end OMA.S_oeis_a289176


theorem OMA.solution : type_of% @OMA.S_oeis_a289176.main := OMA.S_oeis_a289176.full_main
