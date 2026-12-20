import OMAStatements.S_mo_476196

namespace OMA_mo_476196

open OMA.S_mo_476196

-- Part 1: Rigidity of Well-Orders

private lemma wo_inflationary (M : WellOrderModel) (h : Nat → Nat)
    (hmono : ∀ x y, M.lt x y → M.lt (h x) (h y)) :
    ∀ x, x = h x ∨ M.lt x (h x) := by
  intro x
  refine M.wf.induction (C := fun y => y = h y ∨ M.lt y (h y)) x ?_
  intro y ih
  rcases M.lt_trichotomy y (h y) with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq
  · exfalso
    have h1 := ih (h y) hgt
    have h2 := hmono (h y) y hgt
    rcases h1 with heq1 | hlt1
    · rw [← heq1] at h2
      have := M.lt_irrefl (h y)
      simp only [WellOrderModel.lt] at h2
      rw [this] at h2
      exact Bool.noConfusion h2
    · have h3 := M.lt_trans (h y) (h (h y)) (h y) hlt1 h2
      rw [M.lt_irrefl] at h3
      exact Bool.noConfusion h3

private lemma wo_iso_unique (M N : WellOrderModel) (f g : Nat → Nat)
    (hf : IsOrderIso M N f) (hg : IsOrderIso M N g) : ∀ x, f x = g x := by
  have hinv : ∀ (A B : WellOrderModel) (φ : Nat → Nat), IsOrderIso A B φ →
      ∃ ψ : Nat → Nat, IsOrderIso B A ψ ∧ (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) := by
    intro A B φ hφ
    let ψ : Nat → Nat := fun y => Classical.choose (hφ.2 y)
    have hφψ : ∀ y, φ (ψ y) = y := fun y => Classical.choose_spec (hφ.2 y)
    have hφ_inj : ∀ x1 x2, φ x1 = φ x2 → x1 = x2 := by
      intro x1 x2 heq
      rcases A.lt_trichotomy x1 x2 with hlt | h | hgt
      · have h1 := (hφ.1 x1 x2).mp hlt
        rw [heq] at h1; simp only [WellOrderModel.lt, B.lt_irrefl] at h1; exact Bool.noConfusion h1
      · exact h
      · have h1 := (hφ.1 x2 x1).mp hgt
        rw [heq] at h1; simp only [WellOrderModel.lt, B.lt_irrefl] at h1; exact Bool.noConfusion h1
    have hψφ : ∀ x, ψ (φ x) = x := fun x => hφ_inj _ _ (hφψ (φ x))
    refine ⟨ψ, ⟨?_, fun x => ⟨φ x, hψφ x⟩⟩, hψφ, hφψ⟩
    intro y1 y2
    rw [hφ.1 (ψ y1) (ψ y2), hφψ y1, hφψ y2]
  obtain ⟨gInv, hgInv, _, hg_gInv⟩ := hinv M N g hg
  obtain ⟨fInv, hfInv, _, hf_fInv⟩ := hinv M N f hf
  have h1 : ∀ x, x = gInv (f x) ∨ M.lt x (gInv (f x)) :=
    wo_inflationary M (fun x => gInv (f x)) (fun x y hxy => (hgInv.1 _ _).mp ((hf.1 _ _).mp hxy))
  have h2 : ∀ x, x = fInv (g x) ∨ M.lt x (fInv (g x)) :=
    wo_inflationary M (fun x => fInv (g x)) (fun x y hxy => (hfInv.1 _ _).mp ((hg.1 _ _).mp hxy))
  intro x
  rcases h1 x with heq1 | hlt1
  · rw [← hg_gInv (f x), ← heq1]
  · exfalso
    have hlt_N : N.lt (g x) (f x) := by
      have := (hg.1 x (gInv (f x))).mp hlt1
      rw [hg_gInv] at this; exact this
    rcases h2 x with heq2 | hlt2
    · have : f x = g x := by rw [← hf_fInv (g x), ← heq2]
      rw [this] at hlt_N; simp only [WellOrderModel.lt, N.lt_irrefl] at hlt_N; exact Bool.noConfusion hlt_N
    · have hlt_N' : N.lt (f x) (g x) := by
        have := (hf.1 x (fInv (g x))).mp hlt2
        rw [hf_fInv] at this; exact this
      have hbad := N.lt_trans _ _ _ hlt_N hlt_N'
      rw [N.lt_irrefl] at hbad; exact Bool.noConfusion hbad

-- Part 2: Successor clarification of ω and ω + ω obstruction

private lemma succ_chain_unique (M : SuccModel) (s t : Nat → Nat)
    (hs0 : s 0 = M.zero) (hs : ∀ k, M.isSucc (s k) (s (k + 1)) = true)
    (ht0 : t 0 = M.zero) (ht : ∀ k, M.isSucc (t k) (t (k + 1)) = true) :
    ∀ n, s n = t n := by
  intro n
  induction n with
  | zero => rw [hs0, ht0]
  | succ n ih =>
    have h1 := (M.isSucc_iff (s n) (s (n + 1))).mp (hs n)
    have h2 := (M.isSucc_iff (t n) (t (n + 1))).mp (ht n)
    rw [← ih] at h2
    rcases M.toWellOrderModel.lt_trichotomy (s (n + 1)) (t (n + 1)) with hlt | heq | hgt
    · exact absurd hlt (h2.2 (s (n + 1)) h1.1)
    · exact heq
    · exact absurd hgt (h1.2 (t (n + 1)) h2.1)

private lemma succ_chain_strictMono (M : SuccModel) (s : Nat → Nat)
    (hs : ∀ k, M.isSucc (s k) (s (k + 1)) = true) :
    ∀ m n, m < n → M.toWellOrderModel.lt (s m) (s n) := by
  intro m n hmn
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep := ((M.isSucc_iff (s n) (s (n + 1))).mp (hs n)).1
    by_cases h : m = n
    · subst h; exact hstep
    · exact M.toWellOrderModel.lt_trans _ _ _ (ih (by omega)) hstep

private lemma succ_omega_iso (M N : SuccModel)
    (hM : ∀ x, ∃ n, ∃ s : Nat → Nat, s 0 = M.zero ∧ (∀ k, M.isSucc (s k) (s (k + 1)) = true) ∧ s n = x)
    (hN : ∀ y, ∃ n, ∃ t : Nat → Nat, t 0 = N.zero ∧ (∀ k, N.isSucc (t k) (t (k + 1)) = true) ∧ t n = y) :
    ∃ f : Nat → Nat, IsOrderIso M.toWellOrderModel N.toWellOrderModel f := by
  obtain ⟨_, sM, hsM0, hsM, _⟩ := hM M.zero
  obtain ⟨_, sN, hsN0, hsN, _⟩ := hN N.zero
  have hMsurj : ∀ x, ∃ n, sM n = x := by
    intro x
    obtain ⟨n, s, hs0, hs, hsn⟩ := hM x
    exact ⟨n, by rw [succ_chain_unique M sM s hsM0 hsM hs0 hs n, hsn]⟩
  have hNsurj : ∀ y, ∃ n, sN n = y := by
    intro y
    obtain ⟨n, t, ht0, ht, htn⟩ := hN y
    exact ⟨n, by rw [succ_chain_unique N sN t hsN0 hsN ht0 ht n, htn]⟩
  let idxM : Nat → Nat := fun x => Classical.choose (hMsurj x)
  have hidxM : ∀ x, sM (idxM x) = x := fun x => Classical.choose_spec (hMsurj x)
  have hsM_lt : ∀ m n, M.toWellOrderModel.lt (sM m) (sM n) ↔ m < n := by
    intro m n
    constructor
    · intro hlt
      by_cases h : m < n
      · exact h
      · exfalso
        by_cases heq : m = n
        · subst heq; simp only [WellOrderModel.lt, M.toWellOrderModel.lt_irrefl] at hlt; exact Bool.noConfusion hlt
        · have hgt := succ_chain_strictMono M sM hsM n m (by omega)
          have hbad := M.toWellOrderModel.lt_trans _ _ _ hlt hgt
          rw [M.toWellOrderModel.lt_irrefl] at hbad; exact Bool.noConfusion hbad
    · exact succ_chain_strictMono M sM hsM m n
  have hsN_lt : ∀ m n, N.toWellOrderModel.lt (sN m) (sN n) ↔ m < n := by
    intro m n
    constructor
    · intro hlt
      by_cases h : m < n
      · exact h
      · exfalso
        by_cases heq : m = n
        · subst heq; simp only [WellOrderModel.lt, N.toWellOrderModel.lt_irrefl] at hlt; exact Bool.noConfusion hlt
        · have hgt := succ_chain_strictMono N sN hsN n m (by omega)
          have hbad := N.toWellOrderModel.lt_trans _ _ _ hlt hgt
          rw [N.toWellOrderModel.lt_irrefl] at hbad; exact Bool.noConfusion hbad
    · exact succ_chain_strictMono N sN hsN m n
  refine ⟨fun x => sN (idxM x), ?_, ?_⟩
  · intro x y
    dsimp only
    rw [hsN_lt, ← hsM_lt, hidxM x, hidxM y]
  · intro y
    obtain ⟨n, hn⟩ := hNsurj y
    refine ⟨sM n, ?_⟩
    have hidx : idxM (sM n) = n := by
      have h1 := hidxM (sM n)
      by_cases h : idxM (sM n) = n
      · exact h
      · exfalso
        by_cases hlt : idxM (sM n) < n
        · have := succ_chain_strictMono M sM hsM (idxM (sM n)) n hlt
          rw [h1] at this; simp only [WellOrderModel.lt, M.toWellOrderModel.lt_irrefl] at this; exact Bool.noConfusion this
        · have := succ_chain_strictMono M sM hsM n (idxM (sM n)) (by omega)
          rw [h1] at this; simp only [WellOrderModel.lt, M.toWellOrderModel.lt_irrefl] at this; exact Bool.noConfusion this
    dsimp only; rw [hidx, hn]

private def omegaPlusOmegaLt (x y : Nat) : Bool :=
  if x % 2 = y % 2 then decide (x < y) else decide (x % 2 < y % 2)

private lemma omegaPlusOmega_wf : WellFounded (fun x y => omegaPlusOmegaLt x y = true) := by
  have heven : ∀ k, Acc (fun x y => omegaPlusOmegaLt x y = true) (2 * k) := by
    intro k
    induction k with
    | zero =>
      refine Acc.intro 0 (fun y hy => ?_)
      simp [omegaPlusOmegaLt] at hy
    | succ k ih =>
      refine Acc.intro (2 * (k + 1)) (fun y hy => ?_)
      have hy0 : y % 2 = 0 ∧ y < 2 * (k + 1) := by
        simp only [omegaPlusOmegaLt] at hy
        by_cases h : y % 2 = (2 * (k + 1)) % 2
        · simp at hy; omega
        · simp at hy; omega
      have hyeq : y = 2 * (y / 2) := by omega
      rw [hyeq]
      by_cases hlt : y / 2 = k
      · rw [hlt]; exact ih
      · exact ih.inv (by simp [omegaPlusOmegaLt]; omega)
  have hodd : ∀ k, Acc (fun x y => omegaPlusOmegaLt x y = true) (2 * k + 1) := by
    intro k
    induction k with
    | zero =>
      refine Acc.intro 1 (fun y hy => ?_)
      have hy0 : y % 2 = 0 := by
        simp only [omegaPlusOmegaLt] at hy
        by_cases h : y % 2 = 1 % 2
        · simp [h] at hy; omega
        · simp [h] at hy; omega
      have hyeq : y = 2 * (y / 2) := by omega
      rw [hyeq]; exact heven (y / 2)
    | succ k ih =>
      refine Acc.intro (2 * (k + 1) + 1) (fun y hy => ?_)
      by_cases h : y % 2 = 0
      · have hyeq : y = 2 * (y / 2) := by omega
        rw [hyeq]; exact heven (y / 2)
      · have hy1 : y % 2 = 1 ∧ y < 2 * (k + 1) + 1 := by
          simp only [omegaPlusOmegaLt] at hy
          have hmod : y % 2 = (2 * (k + 1) + 1) % 2 := by omega
          simp [hmod] at hy; omega
        have hyeq : y = 2 * (y / 2) + 1 := by omega
        rw [hyeq]
        by_cases hlt : y / 2 = k
        · rw [hlt]; exact ih
        · exact ih.inv (by simp [omegaPlusOmegaLt]; omega)
  refine ⟨fun x => ?_⟩
  by_cases h : x % 2 = 0
  · have : x = 2 * (x / 2) := by omega
    rw [this]; exact heven (x / 2)
  · have : x = 2 * (x / 2) + 1 := by omega
    rw [this]; exact hodd (x / 2)

private def omegaPlusOmegaModel : SuccModel where
  ltBool := omegaPlusOmegaLt
  lt_irrefl := fun x => by simp [omegaPlusOmegaLt]
  lt_trans := fun x y z hxy hyz => by
    simp only [omegaPlusOmegaLt] at hxy hyz ⊢
    by_cases h1 : x % 2 = y % 2 <;> by_cases h2 : y % 2 = z % 2 <;> by_cases h3 : x % 2 = z % 2
    · rw [if_pos h1, decide_eq_true_eq] at hxy; rw [if_pos h2, decide_eq_true_eq] at hyz
      rw [if_pos h3, decide_eq_true_eq]; omega
    · omega
    · omega
    · rw [if_pos h1, decide_eq_true_eq] at hxy; rw [if_neg h2, decide_eq_true_eq] at hyz
      rw [if_neg h3, decide_eq_true_eq]; omega
    · omega
    · rw [if_neg h1, decide_eq_true_eq] at hxy; rw [if_pos h2, decide_eq_true_eq] at hyz
      rw [if_neg h3, decide_eq_true_eq]; omega
    · rw [if_neg h1, decide_eq_true_eq] at hxy; rw [if_neg h2, decide_eq_true_eq] at hyz; omega
    · rw [if_neg h1, decide_eq_true_eq] at hxy; rw [if_neg h2, decide_eq_true_eq] at hyz; omega
  lt_trichotomy := fun x y => by
    simp only [omegaPlusOmegaLt]
    by_cases h : x % 2 = y % 2
    · simp [h]; omega
    · have h' : y % 2 ≠ x % 2 := Ne.symm h
      simp [h, h']; omega
  wf := omegaPlusOmega_wf
  zero := 0
  zero_le := fun x => by
    simp only [WellOrderModel.lt, omegaPlusOmegaLt]
    by_cases h : 0 % 2 = x % 2
    · simp [h]; omega
    · simp [h]; omega
  isSucc := fun x y => decide (y = x + 2)
  isSucc_iff := fun x y => by
    simp only [decide_eq_true_eq, WellOrderModel.lt, omegaPlusOmegaLt]
    constructor
    · rintro rfl
      refine ⟨by have hmod : x % 2 = (x + 2) % 2 := by omega
                 rw [if_pos hmod, decide_eq_true_eq]; omega, fun z hz1 hz2 => ?_⟩
      by_cases h1 : x % 2 = z % 2
      · have h2 : z % 2 = (x + 2) % 2 := by omega
        rw [if_pos h1, decide_eq_true_eq] at hz1; rw [if_pos h2, decide_eq_true_eq] at hz2; omega
      · have h2 : z % 2 ≠ (x + 2) % 2 := by omega
        rw [if_neg h1, decide_eq_true_eq] at hz1; rw [if_neg h2, decide_eq_true_eq] at hz2; omega
    · rintro ⟨hxy, hno⟩
      by_cases h : x % 2 = y % 2
      · rw [if_pos h, decide_eq_true_eq] at hxy
        by_cases heq : y = x + 2
        · exact heq
        · exfalso
          apply hno (x + 2)
          · have hmod : x % 2 = (x + 2) % 2 := by omega
            rw [if_pos hmod, decide_eq_true_eq]; omega
          · have hmod : (x + 2) % 2 = y % 2 := by omega
            rw [if_pos hmod, decide_eq_true_eq]; omega
      · exfalso
        rw [if_neg h, decide_eq_true_eq] at hxy
        apply hno (x + 2)
        · have hmod : x % 2 = (x + 2) % 2 := by omega
          rw [if_pos hmod, decide_eq_true_eq]; omega
        · have hmod : (x + 2) % 2 ≠ y % 2 := by omega
          rw [if_neg hmod, decide_eq_true_eq]; omega

private lemma part2_obstruction :
    ∃ (M : SuccModel) (w : Nat),
      w ≠ M.zero ∧
      (∀ x, M.isSucc x w = false) ∧
      (∀ (s : Nat → Nat), s 0 = M.zero → (∀ k, M.isSucc (s k) (s (k + 1)) = true) →
        ∀ n, M.toWellOrderModel.lt (s n) w) := by
  refine ⟨omegaPlusOmegaModel, 1, by decide, fun x => by simp [omegaPlusOmegaModel], ?_⟩
  intro s hs0 hs n
  have hsn : s n = 2 * n := by
    induction n with
    | zero => exact hs0
    | succ n ih =>
      have hstep := hs n
      simp only [omegaPlusOmegaModel, decide_eq_true_eq] at hstep
      omega
  rw [hsn]
  simp only [WellOrderModel.lt, omegaPlusOmegaModel, omegaPlusOmegaLt]
  simp

-- Part 3: Constructive WO(ε₀) and sharp ε₀ fixed-point boundary

private lemma preLt_irrefl (a : PreCNF) : preLt a a = false := by
  induction a with
  | zero => rfl
  | add a b iha ihb => simp [preLt, iha, ihb]

private lemma preLt_trans (a b c : PreCNF) :
    preLt a b = true → preLt b c = true → preLt a c = true := by
  induction a generalizing b c with
  | zero =>
    cases b with
    | zero => intro h; simp [preLt] at h
    | add _ _ =>
      cases c with
      | zero => intro _ h; simp [preLt] at h
      | add _ _ => intro _ _; rfl
  | add a1 b1 iha ihb =>
    cases b with
    | zero => intro h; simp [preLt] at h
    | add a2 b2 =>
      cases c with
      | zero => intro _ h; simp [preLt] at h
      | add a3 b3 =>
        simp only [preLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
        · exact Or.inl (iha a2 a3 h1 h2)
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr ⟨rfl, ihb b2 b3 h1 h2⟩

private lemma preLt_trichotomy (a b : PreCNF) :
    preLt a b = true ∨ a = b ∨ preLt b a = true := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact Or.inr (Or.inl rfl)
    | add _ _ => exact Or.inl rfl
  | add a1 b1 iha ihb =>
    cases b with
    | zero => exact Or.inr (Or.inr rfl)
    | add a2 b2 =>
      rcases iha a2 with hlt | rfl | hgt
      · exact Or.inl (by simp [preLt, hlt])
      · rcases ihb b2 with hlt | rfl | hgt
        · exact Or.inl (by simp [preLt, hlt])
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simp [preLt, hgt]))
      · exact Or.inr (Or.inr (by simp [preLt, hgt]))

private lemma isCNF_add_left {a b : PreCNF} (h : isCNF (PreCNF.add a b) = true) :
    isCNF a = true := by
  cases b with
  | zero => exact h
  | add b1 b2 => simp [isCNF] at h; exact h.1.1

private lemma isCNF_add_right {a b : PreCNF} (h : isCNF (PreCNF.add a b) = true) :
    isCNF b = true := by
  cases b with
  | zero => rfl
  | add b1 b2 => simp [isCNF] at h; exact h.1.2

private def cnfZero : CNF := ⟨PreCNF.zero, rfl⟩

private lemma cnf_lt_omegaPow (a : CNF) : cnfLt a (cnfOmegaPow a) := by
  rcases a with ⟨t, ht⟩
  simp only [cnfLt, cnfOmegaPow]
  induction t with
  | zero => rfl
  | add a1 b1 iha _ =>
    simp only [preLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left
    have h1 := iha (isCNF_add_left ht)
    cases b1 with
    | zero => exact h1
    | add _ _ => exact preLt_trans _ _ _ h1 (by simp [preLt])

private lemma cnf_acc_zero : Acc cnfLt cnfZero :=
  Acc.intro cnfZero (fun y hy => by cases h : y.val <;> simp [cnfLt, cnfZero, h, preLt] at hy)

private lemma cnf_acc_add_of_bound (e : CNF)
    (he : ∀ y : CNF, cnfLt y (cnfOmegaPow e) → Acc cnfLt y) :
    ∀ r : CNF, Acc cnfLt r → ∀ h : isCNF (PreCNF.add e.val r.val) = true,
      Acc cnfLt ⟨PreCNF.add e.val r.val, h⟩ := by
  intro r hr
  induction hr with
  | intro r _ ihr =>
    intro h
    refine Acc.intro (⟨PreCNF.add e.val r.val, h⟩ : CNF) (fun y hy => ?_)
    rcases y with ⟨yt, hyt⟩
    cases yt with
    | zero => exact cnf_acc_zero
    | add e' r' =>
      simp only [cnfLt, preLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
      rcases hy with hlt | ⟨heq, hlt⟩
      · exact he ⟨PreCNF.add e' r', hyt⟩ (by simp [cnfLt, cnfOmegaPow, preLt, hlt])
      · subst heq
        exact ihr ⟨r', isCNF_add_right hyt⟩ hlt hyt

private lemma cnf_bound_of_acc (a : CNF) (ha : Acc cnfLt a) :
    ∀ y : CNF, cnfLt y (cnfOmegaPow a) → Acc cnfLt y := by
  induction ha with
  | intro a _ iha =>
    intro y hy
    rcases y with ⟨yt, hyt⟩
    induction yt with
    | zero => exact cnf_acc_zero
    | add e r _ ihr =>
      have he_lt : cnfLt ⟨e, isCNF_add_left hyt⟩ a := by
        simp only [cnfLt, cnfOmegaPow, preLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
        rcases hy with hlt | ⟨_, hlt⟩
        · exact hlt
        · cases r <;> simp [preLt] at hlt
      have hr_lt : cnfLt ⟨r, isCNF_add_right hyt⟩ (cnfOmegaPow a) := by
        cases r with
        | zero => simp [cnfLt, cnfOmegaPow, preLt]
        | add r1 r2 =>
          have hle : preLt e r1 = false := by simp [isCNF] at hyt; exact hyt.2
          have hr1_lt : preLt r1 a.val = true := by
            rcases preLt_trichotomy r1 e with h1 | rfl | h1
            · exact preLt_trans r1 e a.val h1 he_lt
            · exact he_lt
            · rw [h1] at hle; exact Bool.noConfusion hle
          simp [cnfLt, cnfOmegaPow, preLt, hr1_lt]
      exact cnf_acc_add_of_bound ⟨e, isCNF_add_left hyt⟩ (iha ⟨e, isCNF_add_left hyt⟩ he_lt)
        ⟨r, isCNF_add_right hyt⟩ (ihr (isCNF_add_right hyt) hr_lt) hyt

private lemma cnfLt_wf : WellFounded cnfLt := by
  refine ⟨fun x => ?_⟩
  rcases x with ⟨t, ht⟩
  induction t with
  | zero => exact cnf_acc_zero
  | add e r ihe ihr =>
    exact cnf_acc_add_of_bound ⟨e, isCNF_add_left ht⟩
      (cnf_bound_of_acc ⟨e, isCNF_add_left ht⟩ (ihe (isCNF_add_left ht)))
      ⟨r, isCNF_add_right ht⟩ (ihr (isCNF_add_right ht)) ht

-- CNF arithmetic

private def preAdd : PreCNF → PreCNF → PreCNF
  | PreCNF.zero, y => y
  | x, PreCNF.zero => x
  | PreCNF.add a b, PreCNF.add c d =>
      if preLt a c then PreCNF.add c d
      else PreCNF.add a (preAdd b (PreCNF.add c d))

private lemma isCNF_preAdd (x y : PreCNF) (hx : isCNF x = true) (hy : isCNF y = true) :
    isCNF (preAdd x y) = true := by
  induction x with
  | zero => exact hy
  | add a b _ ihb =>
    cases y with
    | zero => exact hx
    | add c d =>
      simp only [preAdd]
      by_cases hlt : preLt a c = true
      · simp [hlt, hy]
      · simp only [hlt, Bool.false_eq_true, ite_false]
        have hih := ihb (isCNF_add_right hx)
        cases hb : preAdd b (PreCNF.add c d) with
        | zero => simp only [isCNF]; exact isCNF_add_left hx
        | add e f =>
          simp only [isCNF, Bool.and_eq_true, Bool.not_eq_true']
          rw [hb] at hih
          refine ⟨⟨isCNF_add_left hx, hih⟩, ?_⟩
          cases b with
          | zero =>
            simp [preAdd] at hb
            rcases hb with ⟨rfl, rfl⟩
            cases h : preLt a c
            · rfl
            · exact absurd h hlt
          | add b1 b2 =>
            simp only [preAdd] at hb
            by_cases hbc : preLt b1 c = true
            · simp [hbc] at hb
              rcases hb with ⟨rfl, rfl⟩
              cases h : preLt a c
              · rfl
              · exact absurd h hlt
            · simp [hbc] at hb
              rcases hb with ⟨rfl, rfl⟩
              simp [isCNF] at hx
              exact hx.2

private def cnfAdd (x y : CNF) : CNF :=
  ⟨preAdd x.val y.val, isCNF_preAdd x.val y.val x.property y.property⟩

private lemma preAdd_zero_right (x : PreCNF) : preAdd x PreCNF.zero = x := by
  cases x <;> rfl

private lemma preAdd_strictMono_right (x y1 y2 : PreCNF) :
    preLt y1 y2 = true → preLt (preAdd x y1) (preAdd x y2) = true := by
  induction x generalizing y1 y2 with
  | zero => intro h; exact h
  | add a b _ ihb =>
    intro h
    cases y1 with
    | zero =>
      cases y2 with
      | zero => simp [preLt] at h
      | add c2 d2 =>
        simp only [preAdd]
        by_cases hlt : preLt a c2 = true
        · simp [hlt, preLt]
        · simp only [hlt, Bool.false_eq_true, ite_false]
          have h0 : preLt b (preAdd b (PreCNF.add c2 d2)) = true := by
            have := ihb PreCNF.zero (PreCNF.add c2 d2) rfl
            rw [preAdd_zero_right] at this
            exact this
          simp [preLt, h0]
    | add c1 d1 =>
      cases y2 with
      | zero => simp [preLt] at h
      | add c2 d2 =>
        simp only [preAdd]
        by_cases h1 : preLt a c1 = true
        · have h2 : preLt a c2 = true := by
            simp only [preLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with hc | ⟨rfl, _⟩
            · exact preLt_trans a c1 c2 h1 hc
            · exact h1
          simp [h1, h2, h]
        · by_cases h2 : preLt a c2 = true
          · simp [h1, h2, preLt]
          · simp [h1, h2, preLt, ihb (PreCNF.add c1 d1) (PreCNF.add c2 d2) h]

private lemma cnfAdd_strictMono_right (x y1 y2 : CNF) :
    cnfLt y1 y2 ↔ cnfLt (cnfAdd x y1) (cnfAdd x y2) := by
  constructor
  · exact preAdd_strictMono_right x.val y1.val y2.val
  · intro h
    rcases preLt_trichotomy y1.val y2.val with hlt | heq | hgt
    · exact hlt
    · exfalso
      have : y1 = y2 := Subtype.ext heq
      subst this
      simp only [cnfLt, preLt_irrefl] at h
      exact Bool.noConfusion h
    · exfalso
      have hbad := preLt_trans _ _ _ h (preAdd_strictMono_right x.val y2.val y1.val hgt)
      change preLt (preAdd x.val y1.val) (preAdd x.val y1.val) = true at hbad
      rw [preLt_irrefl] at hbad
      exact Bool.noConfusion hbad

private lemma cnfAdd_absorb (a b y : CNF) (hab : cnfLt a b)
    (hby : cnfOmegaPow b = y ∨ cnfLt (cnfOmegaPow b) y) :
    cnfAdd (cnfOmegaPow a) y = y := by
  apply Subtype.ext
  rcases y with ⟨yt, hyt⟩
  cases yt with
  | zero =>
    exfalso
    rcases hby with h1 | h2
    · exact PreCNF.noConfusion (congrArg Subtype.val h1)
    · simp [cnfLt, cnfOmegaPow, preLt] at h2
  | add c d =>
    have hac : preLt a.val c = true := by
      rcases hby with h1 | h2
      · have : b.val = c := by
          have := congrArg Subtype.val h1
          simp [cnfOmegaPow] at this
          exact this.1
        rw [← this]; exact hab
      · simp only [cnfLt, cnfOmegaPow, preLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
        rcases h2 with hbc | ⟨rfl, _⟩
        · exact preLt_trans a.val b.val c hab hbc
        · exact hab
    simp [cnfAdd, cnfOmegaPow, preAdd, hac]

private lemma cnfAdd_principal (b x y : CNF)
    (hx : cnfLt x (cnfOmegaPow b)) (hy : cnfLt y (cnfOmegaPow b)) :
    cnfLt (cnfAdd x y) (cnfOmegaPow b) := by
  rcases x with ⟨xt, hxt⟩
  cases xt with
  | zero => exact hy
  | add a r =>
    rcases y with ⟨yt, hyt⟩
    cases yt with
    | zero => exact hx
    | add c d =>
      simp only [cnfLt, cnfOmegaPow, preLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx hy ⊢
      have ha : preLt a b.val = true := by
        rcases hx with h | ⟨_, h⟩
        · exact h
        · cases r <;> simp [preLt] at h
      have hc : preLt c b.val = true := by
        rcases hy with h | ⟨_, h⟩
        · exact h
        · cases d <;> simp [preLt] at h
      simp only [cnfAdd, preAdd]
      by_cases hac : preLt a c = true
      · simp [hac, preLt, hc]
      · simp [hac, preLt, ha]

-- Part 4: Uniform coding `code : ExpClarifiedModel → Nat → CNF`
-- Define `code M x` directly as the unique initial-segment embedding of `M` into `CNF`
-- by proving by `M.wf.induction` that `codeAux` (via `cnf_decomp`) is a strict order embedding
-- onto a downward-closed initial segment of `CNF`.

private lemma exp_lt_irrefl (M : ExpClarifiedModel) (x : Nat) : ¬ M.toWellOrderModel.lt x x := by
  simp [WellOrderModel.lt, M.toWellOrderModel.lt_irrefl]

private lemma exp_not_lt_zero (M : ExpClarifiedModel) (x : Nat) : ¬ M.toWellOrderModel.lt x M.zero := by
  intro h
  rcases M.zero_le x with rfl | hgt
  · exact exp_lt_irrefl M M.zero h
  · exact exp_lt_irrefl M x (M.toWellOrderModel.lt_trans _ _ _ h hgt)

private lemma exp_add_le_right (M : ExpClarifiedModel) (x y z : Nat)
    (h : M.isAdd x y z = true) : x = z ∨ M.toWellOrderModel.lt x z := by
  rcases M.zero_le y with rfl | hpos
  · exact Or.inl (M.isAdd_unique x M.zero x z (M.isAdd_zero_right x) h)
  · exact Or.inr ((M.isAdd_strictMono_right x M.zero x y z (M.isAdd_zero_right x) h).mp hpos)

-- Prove existence of an initial-segment embedding for every `M : ExpClarifiedModel`!
-- Even cleaner: for every `x : Nat`, define `codeAux M x` via `M.wf.fix`, AND prove
-- by well-founded induction on `x` that:
-- (1) `M.isOmegaPow a p = true → codeAux M p = cnfOmegaPow (codeAux M a)` (for `p ≤ x`)
-- Wait: let's define `codeAux M x` using `cnf_decomp`:
private noncomputable def codeAux (M : ExpClarifiedModel) : Nat → CNF :=
  M.wf.fix fun x ih =>
    if h0 : x = M.zero then cnfZero
    else
      let hdec := M.cnf_decomp x h0
      let a := Classical.choose hdec
      let ha_spec := Classical.choose_spec hdec
      let _p := Classical.choose ha_spec
      let hp_spec := Classical.choose_spec ha_spec
      let r := Classical.choose hp_spec
      let hr_spec := Classical.choose_spec hp_spec
      cnfAdd (cnfOmegaPow (ih a hr_spec.1)) (ih r hr_spec.2.2.2)

private lemma codeAux_zero (M : ExpClarifiedModel) : codeAux M M.zero = cnfZero := by
  unfold codeAux
  rw [WellFounded.fix_eq]
  simp

private lemma codeAux_ne_zero (M : ExpClarifiedModel) (x : Nat) (h0 : x ≠ M.zero) :
    ∃ a p r,
      M.toWellOrderModel.lt a x ∧
      M.isOmegaPow a p = true ∧
      M.isAdd p r x = true ∧
      M.toWellOrderModel.lt r x ∧
      codeAux M x = cnfAdd (cnfOmegaPow (codeAux M a)) (codeAux M r) := by
  have heq : codeAux M x =
      let hdec := M.cnf_decomp x h0
      let a := Classical.choose hdec
      let ha_spec := Classical.choose_spec hdec
      let _p := Classical.choose ha_spec
      let hp_spec := Classical.choose_spec ha_spec
      let r := Classical.choose hp_spec
      let hr_spec := Classical.choose_spec hp_spec
      cnfAdd (cnfOmegaPow (codeAux M a)) (codeAux M r) := by
    unfold codeAux
    rw [WellFounded.fix_eq]
    simp [h0]
  let hdec := M.cnf_decomp x h0
  let a := Classical.choose hdec
  let ha_spec := Classical.choose_spec hdec
  let p := Classical.choose ha_spec
  let hp_spec := Classical.choose_spec ha_spec
  let r := Classical.choose hp_spec
  let hr_spec := Classical.choose_spec hp_spec
  exact ⟨a, p, r, hr_spec.1, hr_spec.2.1, hr_spec.2.2.1, hr_spec.2.2.2, heq⟩

-- Key uniqueness lemma for CNF decomposition in `M`:
-- If `a1 < x, ω^a1 = p1, p1 + r1 = x, r1 < x` and `a2 < x, ω^a2 = p2, p2 + r2 = x, r2 < x`,
-- then `a1 = a2` and `r1 = r2`!
private lemma exp_cnf_decomp_lt_pow (M : ExpClarifiedModel) (a p b q r x : Nat)
    (hp : M.isOmegaPow a p = true) (hq : M.isOmegaPow b q = true)
    (hadd : M.isAdd p r x = true) (hrx : M.toWellOrderModel.lt r x)
    (hab : M.toWellOrderModel.lt a b) :
    M.toWellOrderModel.lt x q := by
  have hpq : M.toWellOrderModel.lt p q := (M.isOmegaPow_strictMono a p b q hp hq).mp hab
  have hrq : M.toWellOrderModel.lt r q := by
    rcases M.toWellOrderModel.lt_trichotomy r q with hlt | heq | hgt
    · exact hlt
    · exfalso
      have habs := M.isAdd_absorb a p b q r hp hq hab (Or.inl heq.symm)
      have hxr := M.isAdd_unique p r x r hadd habs
      rw [hxr] at hrx
      exact exp_lt_irrefl M r hrx
    · exfalso
      have habs := M.isAdd_absorb a p b q r hp hq hab (Or.inr hgt)
      have hxr := M.isAdd_unique p r x r hadd habs
      rw [hxr] at hrx
      exact exp_lt_irrefl M r hrx
  exact M.isAdd_principal b q p r x hq hpq hrq hadd

private lemma codeAux_strictMono (M : ExpClarifiedModel) :
    ∀ x y, M.toWellOrderModel.lt x y → cnfLt (codeAux M x) (codeAux M y) := by
  intro x y
  -- Induction on y, then x via M.wf!
  refine M.wf.induction (C := fun y => ∀ x, M.toWellOrderModel.lt x y → cnfLt (codeAux M x) (codeAux M y)) y ?_ x
  intro y ihy x hxy
  by_cases hx0 : x = M.zero
  · subst hx0
    have hy0 : y ≠ M.zero := fun h => by rw [h] at hxy; exact exp_not_lt_zero M M.zero hxy
    obtain ⟨b, q, s, _, _, _, _, hcy⟩ := codeAux_ne_zero M y hy0
    rw [codeAux_zero, hcy]
    cases hval : (codeAux M s).val with
    | zero => simp [cnfLt, cnfZero, cnfAdd, cnfOmegaPow, hval, preAdd, preLt]
    | add c d =>
      simp only [cnfLt, cnfZero, cnfAdd, cnfOmegaPow, hval, preAdd]
      by_cases hlt : preLt (codeAux M b).val c = true <;> simp [hlt, preLt]
  · have hy0 : y ≠ M.zero := fun h => by rw [h] at hxy; exact exp_not_lt_zero M x hxy
    obtain ⟨a, p, r, hax, hp, haddx, hrx, hcx⟩ := codeAux_ne_zero M x hx0
    obtain ⟨b, q, s, hby, hq, haddy, hsy, hcy⟩ := codeAux_ne_zero M y hy0
    rw [hcx, hcy]
    rcases M.toWellOrderModel.lt_trichotomy a b with hab | rfl | hba
    · -- a < b: then codeAux a < codeAux b, and r < q (Wait: need codeAux r < ω^(codeAux b)!)
      have hcab : cnfLt (codeAux M a) (codeAux M b) := ihy b hby a hab
      have hcr_lt : cnfLt (codeAux M r) (cnfOmegaPow (codeAux M b)) := by
        -- r < x < y, and in fact x < q! Wait: we can prove codeAux M r < ω^(codeAux M b) by showing
        -- ∀ z < q, codeAux M z < ω^(codeAux M b) — or by inner induction on r!
        -- Even simpler: prove `∀ z < y, z < q → codeAux M z < ω^(codeAux M b)` by M.wf.induction on z!
        have hlt_q : ∀ z, M.toWellOrderModel.lt z y → M.toWellOrderModel.lt z q →
            cnfLt (codeAux M z) (cnfOmegaPow (codeAux M b)) := by
          intro z
          refine M.wf.induction (C := fun z => M.toWellOrderModel.lt z y → M.toWellOrderModel.lt z q →
            cnfLt (codeAux M z) (cnfOmegaPow (codeAux M b))) z ?_
          intro z ihz hzy hzq
          by_cases hz0 : z = M.zero
          · subst hz0; rw [codeAux_zero]; simp [cnfLt, cnfZero, cnfOmegaPow, preLt]
          · obtain ⟨az, pz, rz, haz, hpz, haddz, hrz, hcz⟩ := codeAux_ne_zero M z hz0
            rw [hcz]
            have hpz_le : pz = z ∨ M.toWellOrderModel.lt pz z := exp_add_le_right M pz rz z haddz
            have hpz_q : M.toWellOrderModel.lt pz q := by
              rcases hpz_le with rfl | hlt
              · exact hzq
              · exact M.toWellOrderModel.lt_trans _ _ _ hlt hzq
            have haz_b : M.toWellOrderModel.lt az b := (M.isOmegaPow_strictMono az pz b q hpz hq).mpr hpz_q
            have hcaz_b : cnfLt (codeAux M az) (codeAux M b) := ihy b hby az haz_b
            have hcrz_b : cnfLt (codeAux M rz) (cnfOmegaPow (codeAux M b)) :=
              ihz rz hrz (M.toWellOrderModel.lt_trans _ _ _ hrz hzy) (M.toWellOrderModel.lt_trans _ _ _ hrz hzq)
            exact cnfAdd_principal (codeAux M b) (cnfOmegaPow (codeAux M az)) (codeAux M rz)
              (by simp only [cnfLt, cnfOmegaPow, preLt, Bool.or_eq_true]; exact Or.inl hcaz_b) hcrz_b
        have hxq : M.toWellOrderModel.lt x q := exp_cnf_decomp_lt_pow M a p b q r x hp hq haddx hrx hab
        exact hlt_q r (M.toWellOrderModel.lt_trans _ _ _ hrx hxy) (M.toWellOrderModel.lt_trans _ _ _ hrx hxq)
      have hcx_lt : cnfLt (cnfAdd (cnfOmegaPow (codeAux M a)) (codeAux M r)) (cnfOmegaPow (codeAux M b)) :=
        cnfAdd_principal (codeAux M b) (cnfOmegaPow (codeAux M a)) (codeAux M r)
          (by simp only [cnfLt, cnfOmegaPow, preLt, Bool.or_eq_true]; exact Or.inl hcab) hcr_lt
      have hcy_ge : cnfOmegaPow (codeAux M b) = cnfAdd (cnfOmegaPow (codeAux M b)) (codeAux M s) ∨
          cnfLt (cnfOmegaPow (codeAux M b)) (cnfAdd (cnfOmegaPow (codeAux M b)) (codeAux M s)) := by
        cases hs : (codeAux M s).val with
        | zero =>
          left; apply Subtype.ext; simp [cnfAdd, cnfOmegaPow, hs, preAdd_zero_right]
        | add c d =>
          right
          have h0s : cnfLt cnfZero (codeAux M s) := by simp [cnfLt, cnfZero, hs, preLt]
          have := (cnfAdd_strictMono_right (cnfOmegaPow (codeAux M b)) cnfZero (codeAux M s)).mp h0s
          have h0r : cnfAdd (cnfOmegaPow (codeAux M b)) cnfZero = cnfOmegaPow (codeAux M b) :=
            Subtype.ext (preAdd_zero_right _)
          rw [h0r] at this; exact this
      rcases hcy_ge with heq | hlt
      · rw [← heq]; exact hcx_lt
      · exact preLt_trans _ _ _ hcx_lt hlt
    · -- a = b: p = q, so x = p + r < p + s = y ↔ r < s
      have hpq : p = q := M.isOmegaPow_unique a p q hp hq
      subst hpq
      have hrs : M.toWellOrderModel.lt r s := (M.isAdd_strictMono_right p r x s y haddx haddy).mpr hxy
      exact (cnfAdd_strictMono_right (cnfOmegaPow (codeAux M a)) (codeAux M r) (codeAux M s)).mp (ihy s hsy r hrs)
    · -- b < a: impossible since y < p ≤ x < y!
      exfalso
      have hy_p : M.toWellOrderModel.lt y p := exp_cnf_decomp_lt_pow M b q a p s y hq hp haddy hsy hba
      have hp_x : p = x ∨ M.toWellOrderModel.lt p x := exp_add_le_right M p r x haddx
      rcases hp_x with rfl | hlt
      · exact exp_lt_irrefl M y (M.toWellOrderModel.lt_trans _ _ _ hy_p hxy)
      · exact exp_lt_irrefl M y (M.toWellOrderModel.lt_trans _ _ _ (M.toWellOrderModel.lt_trans _ _ _ hy_p hlt) hxy)

private lemma codeAux_lt_iff (M : ExpClarifiedModel) (x y : Nat) :
    M.toWellOrderModel.lt x y ↔ cnfLt (codeAux M x) (codeAux M y) := by
  constructor
  · exact codeAux_strictMono M x y
  · intro h
    rcases M.toWellOrderModel.lt_trichotomy x y with hlt | rfl | hgt
    · exact hlt
    · exfalso; simp [cnfLt, preLt_irrefl] at h
    · exfalso
      have hbad := preLt_trans _ _ _ h (codeAux_strictMono M y x hgt)
      rw [preLt_irrefl] at hbad; exact Bool.noConfusion hbad

private lemma codeAux_omegaPow (M : ExpClarifiedModel) (a p : Nat) (hp : M.isOmegaPow a p = true) :
    codeAux M p = cnfOmegaPow (codeAux M a) := by
  have hp0 : p ≠ M.zero := fun h => by
    have hpos := M.zero_lt_omegaPow a p hp
    rw [h] at hpos; exact exp_lt_irrefl M M.zero hpos
  obtain ⟨a', p', r', _, hp', hadd', hr', hcp⟩ := codeAux_ne_zero M p hp0
  have ha_eq : a' = a := by
    rcases M.toWellOrderModel.lt_trichotomy a' a with hlt | heq | hgt
    · exfalso
      have hpp := exp_cnf_decomp_lt_pow M a' p' a p r' p hp' hp hadd' hr' hlt
      exact exp_lt_irrefl M p hpp
    · exact heq
    · exfalso
      have hpp : M.toWellOrderModel.lt p p' := (M.isOmegaPow_strictMono a p a' p' hp hp').mp hgt
      rcases exp_add_le_right M p' r' p hadd' with rfl | hlt
      · exact exp_lt_irrefl M p' hpp
      · exact exp_lt_irrefl M p (M.toWellOrderModel.lt_trans _ _ _ hpp hlt)
  subst ha_eq
  have hp_eq : p' = p := M.isOmegaPow_unique a' p' p hp' hp
  subst hp_eq
  have hr0 : r' = M.zero := by
    rcases M.zero_le r' with rfl | hpos
    · rfl
    · exfalso
      have hlt := (M.isAdd_strictMono_right p' M.zero p' r' p' (M.isAdd_zero_right p') hadd').mp hpos
      exact exp_lt_irrefl M p' hlt
  subst hr0
  rw [hcp, codeAux_zero]
  exact Subtype.ext (preAdd_zero_right _)

private lemma codeAux_add_omegaPow (M : ExpClarifiedModel) (a p r x : Nat)
    (hp : M.isOmegaPow a p = true) (hadd : M.isAdd p r x = true) :
    codeAux M x = cnfAdd (cnfOmegaPow (codeAux M a)) (codeAux M r) := by
  have hx0 : x ≠ M.zero := fun h => by
    have hpos := M.zero_lt_omegaPow a p hp
    rcases exp_add_le_right M p r x hadd with rfl | hlt
    · rw [h] at hpos; exact exp_lt_irrefl M M.zero hpos
    · rw [h] at hlt; exact exp_not_lt_zero M p hlt
  obtain ⟨a', p', r', _, hp', hadd', hr', hcx⟩ := codeAux_ne_zero M x hx0
  rw [hcx]
  rcases M.toWellOrderModel.lt_trichotomy a a' with hab | rfl | hba
  · -- a < a': then p' ≤ x, wait: if p' ≤ r then p + r = r = x!
    have hpr : p' = r ∨ M.toWellOrderModel.lt p' r := by
      rcases M.toWellOrderModel.lt_trichotomy r p' with hlt | heq | hgt
      · exfalso
        have hp_p' : M.toWellOrderModel.lt p p' := (M.isOmegaPow_strictMono a p a' p' hp hp').mp hab
        have hxp' := M.isAdd_principal a' p' p r x hp' hp_p' hlt hadd
        rcases exp_add_le_right M p' r' x hadd' with rfl | hlt'
        · exact exp_lt_irrefl M p' hxp'
        · exact exp_lt_irrefl M p' (M.toWellOrderModel.lt_trans _ _ _ hlt' hxp')
      · exact Or.inl heq.symm
      · exact Or.inr hgt
    have habs := M.isAdd_absorb a p a' p' r hp hp' hab hpr
    have hxr : x = r := M.isAdd_unique p r x r hadd habs
    subst hxr
    have hc_ab : cnfLt (codeAux M a) (codeAux M a') := codeAux_strictMono M a a' hab
    have hc_p' : cnfOmegaPow (codeAux M a') = codeAux M p' := (codeAux_omegaPow M a' p' hp').symm
    have hc_p'r : cnfOmegaPow (codeAux M a') = codeAux M x ∨ cnfLt (cnfOmegaPow (codeAux M a')) (codeAux M x) := by
      rw [hc_p']
      rcases hpr with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (codeAux_strictMono M p' x hlt)
    rw [← hcx]
    exact (cnfAdd_absorb (codeAux M a) (codeAux M a') (codeAux M x) hc_ab hc_p'r).symm
  · -- a = a': p = p', so r = r'
    have hpeq : p = p' := M.isOmegaPow_unique a p p' hp hp'
    subst hpeq
    have hreq : r = r' := by
      rcases M.toWellOrderModel.lt_trichotomy r r' with hlt | heq | hgt
      · exfalso
        have := (M.isAdd_strictMono_right p r x r' x hadd hadd').mp hlt
        exact exp_lt_irrefl M x this
      · exact heq
      · exfalso
        have := (M.isAdd_strictMono_right p r' x r x hadd' hadd).mp hgt
        exact exp_lt_irrefl M x this
    subst hreq; rfl
  · -- a' < a: impossible since x < p ≤ x!
    exfalso
    have hxp := exp_cnf_decomp_lt_pow M a' p' a p r' x hp' hp hadd' hr' hba
    rcases exp_add_le_right M p r x hadd with rfl | hlt
    · exact exp_lt_irrefl M p hxp
    · exact exp_lt_irrefl M p (M.toWellOrderModel.lt_trans _ _ _ hlt hxp)

private lemma codeAux_down (M : ExpClarifiedModel) :
    ∀ x t, cnfLt t (codeAux M x) → ∃ y, codeAux M y = t := by
  intro x
  refine M.wf.induction (C := fun x => ∀ t, cnfLt t (codeAux M x) → ∃ y, codeAux M y = t) x ?_
  intro x ihx t ht
  by_cases hx0 : x = M.zero
  · subst hx0; rw [codeAux_zero] at ht; cases h : t.val <;> simp [cnfLt, cnfZero, h, preLt] at ht
  · obtain ⟨a, p, r, hax, hp, hadd, hrx, hcx⟩ := codeAux_ne_zero M x hx0
    rw [hcx] at ht
    -- Check if t < ω^(codeAux M a) or ω^(codeAux M a) ≤ t
    rcases preLt_trichotomy t.val (cnfOmegaPow (codeAux M a)).val with hlt_p | heq_p | hgt_p
    · -- t < ω^(codeAux M a): prove by cnfLt_wf induction on t!
      have hbelow : ∀ u : CNF, cnfLt u (cnfOmegaPow (codeAux M a)) → ∃ y, codeAux M y = u := by
        intro u
        refine cnfLt_wf.induction (C := fun u => cnfLt u (cnfOmegaPow (codeAux M a)) → ∃ y, codeAux M y = u) u ?_
        intro u ihu hu
        rcases u with ⟨ut, hut⟩
        cases ut with
        | zero => exact ⟨M.zero, codeAux_zero M⟩
        | add e s =>
          have he_lt : cnfLt ⟨e, isCNF_add_left hut⟩ (codeAux M a) := by
            simp only [cnfLt, cnfOmegaPow, preLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
            rcases hu with h | ⟨_, h⟩
            · exact h
            · cases s <;> simp [preLt] at h
          obtain ⟨b, hcb⟩ := ihx a hax ⟨e, isCNF_add_left hut⟩ he_lt
          have hba : M.toWellOrderModel.lt b a := (codeAux_lt_iff M b a).mpr (by rw [hcb]; exact he_lt)
          obtain ⟨q, hq⟩ := M.omegaPow_down a p b hp hba
          have hs_lt_u : cnfLt ⟨s, isCNF_add_right hut⟩ ⟨PreCNF.add e s, hut⟩ := by
            cases s with
            | zero => rfl
            | add s1 s2 =>
              have hle : preLt e s1 = false := by simp [isCNF] at hut; exact hut.2
              rcases preLt_trichotomy s1 e with h1 | rfl | h1
              · simp [cnfLt, preLt, h1]
              · simp only [cnfLt, preLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                -- Need preLt s2 (add s1 s2) = true, which holds by structural induction!
                have htail : ∀ c d : PreCNF, isCNF (PreCNF.add c d) = true → preLt d (PreCNF.add c d) = true := by
                  intro c d
                  induction d generalizing c with
                  | zero => intro _; rfl
                  | add d1 d2 _ ihd2 =>
                    intro hcd
                    have hle' : preLt c d1 = false := by simp [isCNF] at hcd; exact hcd.2
                    rcases preLt_trichotomy d1 c with h' | rfl | h'
                    · simp [preLt, h']
                    · simp [preLt, ihd2 d1 (isCNF_add_right hcd)]
                    · rw [h'] at hle'; exact Bool.noConfusion hle'
                exact Or.inr ⟨trivial, htail s1 s2 (isCNF_add_right hut)⟩
              · rw [h1] at hle; exact Bool.noConfusion hle
          have hs_lt_pa : cnfLt ⟨s, isCNF_add_right hut⟩ (cnfOmegaPow (codeAux M a)) :=
            preLt_trans _ _ _ hs_lt_u hu
          obtain ⟨ys, hcys⟩ := ihu ⟨s, isCNF_add_right hut⟩ hs_lt_u hs_lt_pa
          have hqp : M.toWellOrderModel.lt q p := (M.isOmegaPow_strictMono b q a p hq hp).mp hba
          have hysp : M.toWellOrderModel.lt ys p :=
            (codeAux_lt_iff M ys p).mpr (by rw [hcys, codeAux_omegaPow M a p hp]; exact hs_lt_pa)
          obtain ⟨y, hy⟩ := M.add_closed_below_pow a p q ys hp hqp hysp
          refine ⟨y, ?_⟩
          rw [codeAux_add_omegaPow M b q ys y hq hy, hcb, hcys]
          apply Subtype.ext
          cases s with
          | zero => simp [cnfAdd, cnfOmegaPow, preAdd_zero_right]
          | add s1 s2 =>
            have hle : preLt e s1 = false := by simp [isCNF] at hut; exact hut.2
            simp [cnfAdd, cnfOmegaPow, preAdd, hle]
      exact hbelow t hlt_p
    · -- t = ω^(codeAux M a)
      exact ⟨p, by rw [codeAux_omegaPow M a p hp]; exact Subtype.ext heq_p.symm⟩
    · -- ω^(codeAux M a) < t < ω^(codeAux M a) + codeAux M r
      -- Then t = add (codeAux M a) s with s < codeAux M r!
      rcases t with ⟨tt, htt⟩
      cases tt with
      | zero => simp [cnfOmegaPow, preLt] at hgt_p
      | add e s =>
        simp only [cnfOmegaPow, preLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hgt_p
        have he_eq : e = (codeAux M a).val := by
          rcases hgt_p with hlt_ae | ⟨heq, _⟩
          · exfalso
            -- If codeAux M a < e, then ω^(codeAux M a) + codeAux M r has leading exp ≥ e > codeAux M a,
            -- so codeAux M r ≥ ω^e > ω^(codeAux M a), wait: r < x so codeAux M r < codeAux M x!
            have hcr_lt : cnfLt (codeAux M r) (cnfAdd (cnfOmegaPow (codeAux M a)) (codeAux M r)) := by
              rw [← hcx]; exact codeAux_strictMono M r x hrx
            -- Actually, preAdd (add a 0) (codeAux M r) has leading exp either a or exp(codeAux M r).
            -- If exp(codeAux M r) > a, then preAdd = codeAux M r, contradicting hcr_lt!
            cases hrval : (codeAux M r).val with
            | zero =>
              simp [cnfLt, cnfAdd, cnfOmegaPow, hrval, preAdd_zero_right, preLt] at ht
              rcases ht with h1 | ⟨rfl, _⟩
              · have := preLt_trans _ _ _ hlt_ae h1; rw [preLt_irrefl] at this; exact Bool.noConfusion this
              · rw [preLt_irrefl] at hlt_ae; exact Bool.noConfusion hlt_ae
            | add r1 r2 =>
              by_cases har1 : preLt (codeAux M a).val r1 = true
              · have : (cnfAdd (cnfOmegaPow (codeAux M a)) (codeAux M r)).val = (codeAux M r).val := by
                  simp [cnfAdd, cnfOmegaPow, hrval, preAdd, har1]
                simp [cnfLt, this, preLt_irrefl] at hcr_lt
              · simp [cnfLt, cnfAdd, cnfOmegaPow, hrval, preAdd, har1, preLt] at ht
                rcases ht with h1 | ⟨rfl, _⟩
                · have := preLt_trans _ _ _ hlt_ae h1; rw [preLt_irrefl] at this; exact Bool.noConfusion this
                · rw [preLt_irrefl] at hlt_ae; exact Bool.noConfusion hlt_ae
          · exact heq.symm
        subst he_eq
        have hs_lt_r : cnfLt ⟨s, isCNF_add_right htt⟩ (codeAux M r) := by
          have h1 : cnfAdd (cnfOmegaPow (codeAux M a)) ⟨s, isCNF_add_right htt⟩ = ⟨PreCNF.add (codeAux M a).val s, htt⟩ := by
            apply Subtype.ext
            cases s with
            | zero => simp [cnfAdd, cnfOmegaPow, preAdd_zero_right]
            | add s1 s2 =>
              have hle : preLt (codeAux M a).val s1 = false := by simp [isCNF] at htt; exact htt.2
              simp [cnfAdd, cnfOmegaPow, preAdd, hle]
          rw [← h1] at ht
          exact (cnfAdd_strictMono_right (cnfOmegaPow (codeAux M a)) ⟨s, isCNF_add_right htt⟩ (codeAux M r)).mpr ht
        obtain ⟨r', hcr'⟩ := ihx r hrx ⟨s, isCNF_add_right htt⟩ hs_lt_r
        have hr'r : M.toWellOrderModel.lt r' r := (codeAux_lt_iff M r' r).mpr (by rw [hcr']; exact hs_lt_r)
        obtain ⟨y, hy⟩ := M.add_down_right p r x r' hadd hr'r
        refine ⟨y, ?_⟩
        rw [codeAux_add_omegaPow M a p r' y hp hy, hcr']
        apply Subtype.ext
        cases s with
        | zero => simp [cnfAdd, cnfOmegaPow, preAdd_zero_right]
        | add s1 s2 =>
          have hle : preLt (codeAux M a).val s1 = false := by simp [isCNF] at htt; exact htt.2
          simp [cnfAdd, cnfOmegaPow, preAdd, hle]

private lemma codeAux_iso (M N : ExpClarifiedModel) (f : Nat → Nat)
    (hf : IsOrderIso M.toWellOrderModel N.toWellOrderModel f) :
    ∀ x, codeAux N (f x) = codeAux M x := by
  intro x
  refine M.wf.induction (C := fun x => codeAux N (f x) = codeAux M x) x ?_
  intro x ih
  rcases preLt_trichotomy (codeAux N (f x)).val (codeAux M x).val with hlt | heq | hgt
  · exfalso
    obtain ⟨x', hx'⟩ := codeAux_down M x (codeAux N (f x)) hlt
    have hx'x : M.toWellOrderModel.lt x' x := (codeAux_lt_iff M x' x).mpr (by rw [hx']; exact hlt)
    have hfx' := ih x' hx'x
    have hlt_N : N.toWellOrderModel.lt (f x') (f x) := (hf.1 x' x).mp hx'x
    have hlt_c := codeAux_strictMono N (f x') (f x) hlt_N
    rw [hfx', hx'] at hlt_c
    simp [cnfLt, preLt_irrefl] at hlt_c
  · exact Subtype.ext heq
  · exfalso
    obtain ⟨y, hy⟩ := codeAux_down N (f x) (codeAux M x) hgt
    obtain ⟨x', rfl⟩ := hf.2 y
    have hlt_N : N.toWellOrderModel.lt (f x') (f x) := (codeAux_lt_iff N (f x') (f x)).mpr (by rw [hy]; exact hgt)
    have hx'x : M.toWellOrderModel.lt x' x := (hf.1 x' x).mpr hlt_N
    have hfx' := ih x' hx'x
    rw [hy] at hfx'
    have hlt_c := codeAux_strictMono M x' x hx'x
    rw [← hfx'] at hlt_c
    simp [cnfLt, preLt_irrefl] at hlt_c

-- Part 5: Concrete models M1, M2 (order type ε₀) and Mω (order type ω)

-- Bijection Nat ↔ CNF via Cantor pairing on PreCNF + enumeration of valid CNFs
private def cPair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

private def preEnc : PreCNF → Nat
  | PreCNF.zero => 0
  | PreCNF.add a b => cPair (preEnc a) (preEnc b) + 1

private lemma cPair_inj (a1 b1 a2 b2 : Nat) (h : cPair a1 b1 = cPair a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  simp only [cPair] at h
  have htri : ∀ s1 s2 : Nat, s1 < s2 → (s1 * (s1 + 1)) / 2 + s1 < (s2 * (s2 + 1)) / 2 := by
    intro s1 s2 hs
    have hle : s1 + 1 ≤ s2 := hs
    have h1 : (s1 + 1) * (s1 + 2) ≤ s2 * (s2 + 1) :=
      Nat.mul_le_mul hle (by omega)
    have h2 : s1 * (s1 + 1) + 2 * s1 + 2 = (s1 + 1) * (s1 + 2) := by grind
    omega
  have hs : a1 + b1 = a2 + b2 := by
    by_cases h1 : a1 + b1 < a2 + b2
    · exfalso
      have := htri (a1 + b1) (a2 + b2) h1
      omega
    · by_cases h2 : a2 + b2 < a1 + b1
      · exfalso
        have := htri (a2 + b2) (a1 + b1) h2
        omega
      · omega
  rw [hs] at h
  omega

private lemma preEnc_inj (t1 t2 : PreCNF) (h : preEnc t1 = preEnc t2) : t1 = t2 := by
  induction t1 generalizing t2 with
  | zero =>
    cases t2 with
    | zero => rfl
    | add _ _ => simp [preEnc] at h
  | add a1 b1 iha ihb =>
    cases t2 with
    | zero => simp [preEnc] at h
    | add a2 b2 =>
      simp only [preEnc] at h
      have hp := cPair_inj (preEnc a1) (preEnc b1) (preEnc a2) (preEnc b2) (by omega)
      rw [iha a2 hp.1, ihb b2 hp.2]

private def cnfOfNat (k : Nat) : CNF :=
  match k with
  | 0 => cnfZero
  | k + 1 => cnfAdd (cnfOmegaPow cnfZero) (cnfOfNat k)

private lemma cnfOfNat_strictMono (m n : Nat) (h : m < n) : cnfLt (cnfOfNat m) (cnfOfNat n) := by
  have hstep : ∀ k, cnfLt (cnfOfNat k) (cnfOfNat (k + 1)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ihk =>
      exact (cnfAdd_strictMono_right (cnfOmegaPow cnfZero) (cnfOfNat k) (cnfOfNat (k + 1))).mp ihk
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hmn : m = n
    · subst hmn; exact hstep m
    · exact preLt_trans _ _ _ (ih (by omega)) (hstep n)

private lemma cnfOfNat_inj (m n : Nat) (h : cnfOfNat m = cnfOfNat n) : m = n := by
  by_cases hlt : m < n
  · exfalso; have := cnfOfNat_strictMono m n hlt; rw [h] at this; simp [cnfLt, preLt_irrefl] at this
  · by_cases hgt : n < m
    · exfalso; have := cnfOfNat_strictMono n m hgt; rw [h] at this; simp [cnfLt, preLt_irrefl] at this
    · omega

-- Existence of a bijection Nat ↔ CNF (via infinite injection CNF → Nat and Nat → CNF):
-- Enumerate valid codes in order!
private def isValidCode (k : Nat) : Prop := ∃ t : CNF, preEnc t.val = k

private lemma exists_min_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := h
  refine Nat.lt_wfRel.wf.induction (C := fun n => P n → ∃ k, P k ∧ ∀ m, m < k → ¬ P m) n ?_ hn
  intro n ih hpn
  by_cases hlt : ∃ m, m < n ∧ P m
  · obtain ⟨m, hmn, hpm⟩ := hlt
    exact ih m hmn hpm
  · exact ⟨n, hpn, fun m hmn hpm => hlt ⟨m, hmn, hpm⟩⟩

private noncomputable def natMin {P : Nat → Prop} (h : ∃ n, P n) : Nat :=
  Classical.choose (exists_min_nat h)

private lemma natMin_spec {P : Nat → Prop} (h : ∃ n, P n) : P (natMin h) :=
  (Classical.choose_spec (exists_min_nat h)).1

private lemma natMin_min {P : Nat → Prop} (h : ∃ n, P n) {m : Nat} (hm : m < natMin h) : ¬ P m :=
  (Classical.choose_spec (exists_min_nat h)).2 m hm

private lemma exists_valid_gt (m : Nat) : ∃ k, m < k ∧ isValidCode k := by
  have hpig : ∀ r : Nat, ∀ f : Nat → Nat, (∀ i j, i ≤ r → j ≤ r → f i = f j → i = j) →
      ∃ i, i ≤ r ∧ r ≤ f i := by
    intro r
    induction r with
    | zero => intro f _; exact ⟨0, Nat.le_refl 0, Nat.zero_le _⟩
    | succ r ih =>
      intro f hinj
      by_cases h : ∃ i, i ≤ r + 1 ∧ r + 1 ≤ f i
      · exact h
      · exfalso
        have hlt : ∀ i, i ≤ r + 1 → f i ≤ r := by
          intro i hi
          by_cases hge : r + 1 ≤ f i
          · exact absurd ⟨i, hi, hge⟩ h
          · omega
        by_cases hr : ∃ j, j ≤ r + 1 ∧ f j = r
        · obtain ⟨j, hjle, hfj⟩ := hr
          let g : Nat → Nat := fun i => if i = j then f (r + 1) else f i
          have hginj : ∀ i1 i2, i1 ≤ r → i2 ≤ r → g i1 = g i2 → i1 = i2 := by
            intro i1 i2 hi1 hi2 heq
            by_cases h1 : i1 = j <;> by_cases h2 : i2 = j
            · rw [h1, h2]
            · simp only [g, h1, h2, ite_true, ite_false] at heq
              have := hinj (r + 1) i2 (Nat.le_refl _) (by omega) heq
              omega
            · simp only [g, h1, h2, ite_true, ite_false] at heq
              have := hinj i1 (r + 1) (by omega) (Nat.le_refl _) heq
              omega
            · simp only [g, h1, h2, ite_false] at heq
              exact hinj i1 i2 (by omega) (by omega) heq
          obtain ⟨i, hi, hgi⟩ := ih g hginj
          by_cases hij : i = j
          · simp only [g, hij, ite_true] at hgi
            have hle1 := hlt (r + 1) (Nat.le_refl _)
            have heq1 : f (r + 1) = r := by omega
            have := hinj (r + 1) j (Nat.le_refl _) hjle (heq1.trans hfj.symm)
            omega
          · simp only [g, hij, ite_false] at hgi
            have hle1 := hlt i (by omega)
            have heq1 : f i = r := by omega
            exact hij (hinj i j (by omega) hjle (heq1.trans hfj.symm))
        · have hlt' : ∀ i, i ≤ r → f i < r := by
            intro i hi
            have hle := hlt i (by omega)
            by_cases heq : f i = r
            · exact absurd ⟨i, by omega, heq⟩ hr
            · omega
          obtain ⟨i, hi, hfi⟩ := ih f (fun i1 i2 hi1 hi2 => hinj i1 i2 (by omega) (by omega))
          have := hlt' i hi
          omega
  obtain ⟨i, _, hge⟩ := hpig (m + 1) (fun i => preEnc (cnfOfNat i).val) (fun i j _ _ h =>
    cnfOfNat_inj i j (Subtype.ext (preEnc_inj _ _ h)))
  exact ⟨preEnc (cnfOfNat i).val, by omega, cnfOfNat i, rfl⟩

private noncomputable def leastValidGt (m : Nat) : Nat :=
  natMin (exists_valid_gt m)

private noncomputable def enumCode : Nat → Nat
  | 0 => 0
  | n + 1 => leastValidGt (enumCode n)

private lemma enumCode_valid (n : Nat) : isValidCode (enumCode n) := by
  cases n with
  | zero => exact ⟨cnfZero, rfl⟩
  | succ n => exact (natMin_spec (exists_valid_gt (enumCode n))).2

private lemma enumCode_strictMono (m n : Nat) (h : m < n) : enumCode m < enumCode n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep : enumCode n < enumCode (n + 1) := (natMin_spec (exists_valid_gt (enumCode n))).1
    by_cases hmn : m = n
    · subst hmn; exact hstep
    · exact Nat.lt_trans (ih (by omega)) hstep

private lemma enumCode_surj (k : Nat) (hk : isValidCode k) : ∃ n, enumCode n = k := by
  have hle : ∀ n, n ≤ enumCode n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      have hstep : enumCode n < enumCode (n + 1) := (natMin_spec (exists_valid_gt (enumCode n))).1
      omega
  have hex : ∃ n, k ≤ enumCode n := ⟨k, hle k⟩
  let n := natMin hex
  have hge : k ≤ enumCode n := natMin_spec hex
  cases hn : n with
  | zero =>
    rw [hn] at hge
    simp only [enumCode] at hge
    exact ⟨0, by simp [enumCode]; omega⟩
  | succ m =>
    have hlt : enumCode m < k := by
      have hnot := natMin_min hex (m := m) (by omega)
      omega
    have hmin := natMin_min (exists_valid_gt (enumCode m)) (m := k)
    have heq : enumCode (m + 1) ≤ k := by
      by_cases hle' : enumCode (m + 1) ≤ k
      · exact hle'
      · exfalso
        exact hmin (by simp only [enumCode, leastValidGt] at hle'; omega) ⟨hlt, hk⟩
    rw [hn] at hge
    exact ⟨m + 1, by omega⟩

private noncomputable def natToCnf (n : Nat) : CNF :=
  Classical.choose (enumCode_valid n)

private lemma preEnc_natToCnf (n : Nat) : preEnc (natToCnf n).val = enumCode n :=
  Classical.choose_spec (enumCode_valid n)

private lemma natToCnf_inj (m n : Nat) (h : natToCnf m = natToCnf n) : m = n := by
  have h1 : enumCode m = enumCode n := by
    rw [← preEnc_natToCnf m, ← preEnc_natToCnf n, h]
  by_cases hlt : m < n
  · exact absurd h1 (Nat.ne_of_lt (enumCode_strictMono m n hlt))
  · by_cases hgt : n < m
    · exact absurd h1.symm (Nat.ne_of_lt (enumCode_strictMono n m hgt))
    · omega

private lemma natToCnf_surj (t : CNF) : ∃ n, natToCnf n = t := by
  obtain ⟨n, hn⟩ := enumCode_surj (preEnc t.val) ⟨t, rfl⟩
  refine ⟨n, Subtype.ext (preEnc_inj _ _ ?_)⟩
  rw [preEnc_natToCnf, hn]

private noncomputable def cnfToNat (t : CNF) : Nat :=
  Classical.choose (natToCnf_surj t)

private lemma natToCnf_cnfToNat (t : CNF) : natToCnf (cnfToNat t) = t :=
  Classical.choose_spec (natToCnf_surj t)

private lemma cnfToNat_natToCnf (n : Nat) : cnfToNat (natToCnf n) = n :=
  natToCnf_inj _ _ (natToCnf_cnfToNat (natToCnf n))

private noncomputable def modelEps0 : ExpClarifiedModel where
  ltBool := fun x y => preLt (natToCnf x).val (natToCnf y).val
  lt_irrefl := fun x => preLt_irrefl (natToCnf x).val
  lt_trans := fun x y z => preLt_trans (natToCnf x).val (natToCnf y).val (natToCnf z).val
  lt_trichotomy := fun x y => by
    rcases preLt_trichotomy (natToCnf x).val (natToCnf y).val with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (natToCnf_inj x y (Subtype.ext h)))
    · exact Or.inr (Or.inr h)
  wf := InvImage.wf natToCnf cnfLt_wf
  zero := cnfToNat cnfZero
  zero_le := fun x => by
    rcases preLt_trichotomy cnfZero.val (natToCnf x).val with h | h | h
    · exact Or.inr (by simp [WellOrderModel.lt, natToCnf_cnfToNat, h])
    · exact Or.inl (by rw [← cnfToNat_natToCnf x]; congr 1; exact (Subtype.ext h).symm)
    · exfalso; cases hval : (natToCnf x).val <;> simp [cnfZero, hval, preLt] at h
  isAdd := fun x y z => decide ((cnfAdd (natToCnf x) (natToCnf y)).val = (natToCnf z).val)
  isOmegaPow := fun a p => decide ((cnfOmegaPow (natToCnf a)).val = (natToCnf p).val)
  isAdd_unique := fun x y z1 z2 h1 h2 => by
    simp only [decide_eq_true_eq] at h1 h2
    exact natToCnf_inj z1 z2 (Subtype.ext (h1.symm.trans h2))
  isOmegaPow_unique := fun a p1 p2 h1 h2 => by
    simp only [decide_eq_true_eq] at h1 h2
    exact natToCnf_inj p1 p2 (Subtype.ext (h1.symm.trans h2))
  isAdd_zero_right := fun x => by
    simp only [decide_eq_true_eq]
    rw [natToCnf_cnfToNat]
    exact preAdd_zero_right _
  zero_lt_omegaPow := fun a p hp => by
    simp only [decide_eq_true_eq] at hp
    simp only [WellOrderModel.lt]
    rw [natToCnf_cnfToNat, ← hp]
    rfl
  isOmegaPow_strictMono := fun a1 p1 a2 p2 h1 h2 => by
    simp only [decide_eq_true_eq] at h1 h2
    simp only [WellOrderModel.lt, ← h1, ← h2, cnfOmegaPow, preLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact Bool.noConfusion h
  isAdd_strictMono_right := fun x y1 z1 y2 z2 h1 h2 => by
    simp only [decide_eq_true_eq] at h1 h2
    have h1' : cnfAdd (natToCnf x) (natToCnf y1) = natToCnf z1 := Subtype.ext h1
    have h2' : cnfAdd (natToCnf x) (natToCnf y2) = natToCnf z2 := Subtype.ext h2
    simp only [WellOrderModel.lt]
    rw [← h1', ← h2']
    exact cnfAdd_strictMono_right (natToCnf x) (natToCnf y1) (natToCnf y2)
  isAdd_absorb := fun a p b q y hp hq hab hqy => by
    simp only [decide_eq_true_eq] at hp hq ⊢
    have hp' : cnfOmegaPow (natToCnf a) = natToCnf p := Subtype.ext hp
    have hq' : cnfOmegaPow (natToCnf b) = natToCnf q := Subtype.ext hq
    rw [← hp']
    exact congrArg Subtype.val (cnfAdd_absorb (natToCnf a) (natToCnf b) (natToCnf y) hab (by
      rcases hqy with rfl | hlt
      · exact Or.inl hq'
      · exact Or.inr (by rw [hq']; exact hlt)))
  isAdd_principal := fun b q x y z hq hx hy hadd => by
    simp only [decide_eq_true_eq] at hq hadd
    have hq' : cnfOmegaPow (natToCnf b) = natToCnf q := Subtype.ext hq
    have hadd' : cnfAdd (natToCnf x) (natToCnf y) = natToCnf z := Subtype.ext hadd
    simp only [WellOrderModel.lt] at hx hy ⊢
    rw [← hq', ← hadd']
    rw [← hq'] at hx hy
    exact cnfAdd_principal (natToCnf b) (natToCnf x) (natToCnf y) hx hy
  cnf_decomp := fun x hx0 => by
    have hne : (natToCnf x).val ≠ PreCNF.zero := fun h => hx0 (by
      rw [← cnfToNat_natToCnf x]; congr 1; exact Subtype.ext h)
    cases hval : (natToCnf x).val with
    | zero => exact absurd hval hne
    | add e s =>
      have he_cnf : isCNF e = true := isCNF_add_left (hval ▸ (natToCnf x).property)
      have hs_cnf : isCNF s = true := isCNF_add_right (hval ▸ (natToCnf x).property)
      let a := cnfToNat ⟨e, he_cnf⟩
      let p := cnfToNat (cnfOmegaPow ⟨e, he_cnf⟩)
      let r := cnfToNat ⟨s, hs_cnf⟩
      have ha_eq : natToCnf a = ⟨e, he_cnf⟩ := natToCnf_cnfToNat _
      have hp_eq : natToCnf p = cnfOmegaPow ⟨e, he_cnf⟩ := natToCnf_cnfToNat _
      have hr_eq : natToCnf r = ⟨s, hs_cnf⟩ := natToCnf_cnfToNat _
      refine ⟨a, p, r, ?_, ?_, ?_, ?_⟩
      · simp only [WellOrderModel.lt, ha_eq, hval]
        have h1 := cnf_lt_omegaPow ⟨e, he_cnf⟩
        have h2 : preLt (cnfOmegaPow ⟨e, he_cnf⟩).val (PreCNF.add e s) = true ∨
            (cnfOmegaPow ⟨e, he_cnf⟩).val = PreCNF.add e s := by
          cases s with
          | zero => exact Or.inr rfl
          | add _ _ => exact Or.inl (by simp [cnfOmegaPow, preLt])
        rcases h2 with hlt | heq
        · exact preLt_trans _ _ _ h1 hlt
        · rw [← heq]; exact h1
      · simp only [decide_eq_true_eq, ha_eq, hp_eq]
      · simp only [decide_eq_true_eq, hp_eq, hr_eq]
        cases s with
        | zero => simp [cnfAdd, cnfOmegaPow, preAdd_zero_right]
        | add s1 s2 =>
          have hle : preLt e s1 = false := by
            have := hval ▸ (natToCnf x).property
            simp [isCNF] at this; exact this.2
          simp [cnfAdd, cnfOmegaPow, preAdd, hle]
      · simp only [WellOrderModel.lt, hr_eq, hval]
        have htail : ∀ c d : PreCNF, isCNF (PreCNF.add c d) = true → preLt d (PreCNF.add c d) = true := by
          intro c d
          induction d generalizing c with
          | zero => intro _; rfl
          | add d1 d2 _ ihd2 =>
            intro hcd
            have hle' : preLt c d1 = false := by simp [isCNF] at hcd; exact hcd.2
            rcases preLt_trichotomy d1 c with h' | rfl | h'
            · simp [preLt, h']
            · simp [preLt, ihd2 d1 (isCNF_add_right hcd)]
            · rw [h'] at hle'; exact Bool.noConfusion hle'
        exact htail e s (hval ▸ (natToCnf x).property)
  omegaPow_down := fun _ _ b _ _ =>
    ⟨cnfToNat (cnfOmegaPow (natToCnf b)), by simp only [decide_eq_true_eq, natToCnf_cnfToNat]⟩
  add_down_right := fun x _ _ y' _ _ =>
    ⟨cnfToNat (cnfAdd (natToCnf x) (natToCnf y')), by simp only [decide_eq_true_eq, natToCnf_cnfToNat]⟩
  add_closed_below_pow := fun _ _ x y _ _ _ =>
    ⟨cnfToNat (cnfAdd (natToCnf x) (natToCnf y)), by simp only [decide_eq_true_eq, natToCnf_cnfToNat]⟩

private def swap01 (n : Nat) : Nat :=
  if n = 0 then 1 else if n = 1 then 0 else n

private lemma swap01_invol (n : Nat) : swap01 (swap01 n) = n := by
  simp only [swap01]
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases h1 : n = 1
    · subst h1; simp
    · simp [h0, h1]

private noncomputable def modelEps0Swapped : ExpClarifiedModel where
  ltBool := fun x y => modelEps0.ltBool (swap01 x) (swap01 y)
  lt_irrefl := fun x => modelEps0.lt_irrefl (swap01 x)
  lt_trans := fun x y z => modelEps0.lt_trans (swap01 x) (swap01 y) (swap01 z)
  lt_trichotomy := fun x y => by
    rcases modelEps0.lt_trichotomy (swap01 x) (swap01 y) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [← swap01_invol x, ← swap01_invol y, h]))
    · exact Or.inr (Or.inr h)
  wf := InvImage.wf swap01 modelEps0.wf
  zero := swap01 modelEps0.zero
  zero_le := fun x => by
    rcases modelEps0.zero_le (swap01 x) with h | h
    · exact Or.inl (by rw [← swap01_invol x, h])
    · exact Or.inr (by simp only [WellOrderModel.lt, swap01_invol]; exact h)
  isAdd := fun x y z => modelEps0.isAdd (swap01 x) (swap01 y) (swap01 z)
  isOmegaPow := fun a p => modelEps0.isOmegaPow (swap01 a) (swap01 p)
  isAdd_unique := fun x y z1 z2 h1 h2 => by
    have := modelEps0.isAdd_unique _ _ _ _ h1 h2
    rw [← swap01_invol z1, ← swap01_invol z2, this]
  isOmegaPow_unique := fun a p1 p2 h1 h2 => by
    have := modelEps0.isOmegaPow_unique _ _ _ h1 h2
    rw [← swap01_invol p1, ← swap01_invol p2, this]
  isAdd_zero_right := fun x => by
    simp only [swap01_invol]; exact modelEps0.isAdd_zero_right (swap01 x)
  zero_lt_omegaPow := fun a p hp => by
    simp only [WellOrderModel.lt, swap01_invol]; exact modelEps0.zero_lt_omegaPow _ _ hp
  isOmegaPow_strictMono := fun a1 p1 a2 p2 h1 h2 =>
    modelEps0.isOmegaPow_strictMono _ _ _ _ h1 h2
  isAdd_strictMono_right := fun x y1 z1 y2 z2 h1 h2 =>
    modelEps0.isAdd_strictMono_right _ _ _ _ _ h1 h2
  isAdd_absorb := fun a p b q y hp hq hab hqy =>
    modelEps0.isAdd_absorb _ _ _ _ _ hp hq hab (by
      rcases hqy with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr hlt)
  isAdd_principal := fun b q x y z hq hx hy hadd =>
    modelEps0.isAdd_principal _ _ _ _ _ hq hx hy hadd
  cnf_decomp := fun x hx0 => by
    have hx' : swap01 x ≠ modelEps0.zero := fun h => hx0 (by rw [← swap01_invol x, h])
    obtain ⟨a, p, r, h1, h2, h3, h4⟩ := modelEps0.cnf_decomp (swap01 x) hx'
    exact ⟨swap01 a, swap01 p, swap01 r, by simp only [WellOrderModel.lt, swap01_invol]; exact h1,
           by simp only [swap01_invol]; exact h2, by simp only [swap01_invol]; exact h3,
           by simp only [WellOrderModel.lt, swap01_invol]; exact h4⟩
  omegaPow_down := fun a p b hp hba => by
    obtain ⟨q, hq⟩ := modelEps0.omegaPow_down _ _ _ hp hba
    exact ⟨swap01 q, by simp only [swap01_invol]; exact hq⟩
  add_down_right := fun x y z y' hadd hy' => by
    obtain ⟨z', hz'⟩ := modelEps0.add_down_right _ _ _ _ hadd hy'
    exact ⟨swap01 z', by simp only [swap01_invol]; exact hz'⟩
  add_closed_below_pow := fun a p x y hp hx hy => by
    obtain ⟨z, hz⟩ := modelEps0.add_closed_below_pow _ _ _ _ hp hx hy
    exact ⟨swap01 z, by simp only [swap01_invol]; exact hz⟩

private def modelOmega : ExpClarifiedModel where
  ltBool := fun x y => decide (x < y)
  lt_irrefl := fun x => by simp
  lt_trans := fun x y z h1 h2 => by simp at h1 h2 ⊢; omega
  lt_trichotomy := fun x y => by simp; omega
  wf := by
    have : (fun x y : Nat => decide (x < y) = true) = (fun x y : Nat => x < y) := by
      funext x y; simp
    rw [this]; exact Nat.lt_wfRel.wf
  zero := 0
  zero_le := fun x => by simp [WellOrderModel.lt]; omega
  isAdd := fun x y z => decide (x + y = z)
  isOmegaPow := fun a p => decide (a = 0 ∧ p = 1)
  isAdd_unique := fun x y z1 z2 h1 h2 => by simp at h1 h2; omega
  isOmegaPow_unique := fun a p1 p2 h1 h2 => by simp at h1 h2; omega
  isAdd_zero_right := fun x => by simp
  zero_lt_omegaPow := fun a p hp => by simp [WellOrderModel.lt] at hp ⊢; omega
  isOmegaPow_strictMono := fun a1 p1 a2 p2 h1 h2 => by simp [WellOrderModel.lt] at h1 h2 ⊢; omega
  isAdd_strictMono_right := fun x y1 z1 y2 z2 h1 h2 => by simp [WellOrderModel.lt] at h1 h2 ⊢; omega
  isAdd_absorb := fun a p b q y hp hq hab _ => by simp [WellOrderModel.lt] at hp hq hab; omega
  isAdd_principal := fun b q x y z hq hx hy hadd => by simp [WellOrderModel.lt] at hq hx hy hadd ⊢; omega
  cnf_decomp := fun x hx0 => ⟨0, 1, x - 1, by simp [WellOrderModel.lt]; omega, by simp, by simp; omega, by simp [WellOrderModel.lt]; omega⟩
  omegaPow_down := fun a p b hp hba => by simp [WellOrderModel.lt] at hp hba; omega
  add_down_right := fun x _ _ y' _ _ => ⟨x + y', by simp⟩
  add_closed_below_pow := fun _ _ x y _ _ _ => ⟨x + y, by simp⟩

private lemma modelEps0_code_eq (x : Nat) : codeAux modelEps0 x = natToCnf x := by
  refine modelEps0.wf.induction (C := fun x => codeAux modelEps0 x = natToCnf x) x ?_
  intro x ih
  by_cases hx0 : x = modelEps0.zero
  · subst hx0; rw [codeAux_zero]; exact (natToCnf_cnfToNat cnfZero).symm
  · obtain ⟨a, p, r, hax, hp, hadd, hrx, hcx⟩ := codeAux_ne_zero modelEps0 x hx0
    rw [hcx, ih a hax, ih r hrx]
    simp only [modelEps0, decide_eq_true_eq] at hp hadd
    have hp' : cnfOmegaPow (natToCnf a) = natToCnf p := Subtype.ext hp
    rw [hp']
    exact Subtype.ext hadd

private lemma part4_full :
    ∃ code : ExpClarifiedModel → Nat → CNF,
      (∀ M x y, M.toWellOrderModel.lt x y ↔ cnfLt (code M x) (code M y)) ∧
      (∀ M x t, cnfLt t (code M x) → ∃ y, code M y = t) ∧
      (∀ M N f, IsOrderIso M.toWellOrderModel N.toWellOrderModel f →
        ∀ x, code N (f x) = code M x) ∧
      (∃ M1 M2 : ExpClarifiedModel,
        M1.zero ≠ M2.zero ∧
        (∀ t : CNF, ∃ x, code M1 x = t) ∧
        (∀ t : CNF, ∃ y, code M2 y = t) ∧
        ∃ f : Nat → Nat, IsOrderIso M1.toWellOrderModel M2.toWellOrderModel f) ∧
      (∃ Mω : ExpClarifiedModel,
        ∃ t : CNF, ∀ x, code Mω x ≠ t) := by
  refine ⟨codeAux, codeAux_lt_iff, codeAux_down, codeAux_iso, ?_, ?_⟩
  · refine ⟨modelEps0, modelEps0Swapped, ?_, ?_, ?_, ?_⟩
    · -- M1.zero ≠ M2.zero
      have hz0 : modelEps0.zero = 0 := by
        change cnfToNat cnfZero = 0
        have : natToCnf 0 = cnfZero := Subtype.ext (preEnc_inj _ _ (by rw [preEnc_natToCnf]; rfl))
        rw [← this, cnfToNat_natToCnf]
      simp [modelEps0Swapped, hz0, swap01]
    · intro t
      exact ⟨cnfToNat t, by rw [modelEps0_code_eq, natToCnf_cnfToNat]⟩
    · have hiso : IsOrderIso modelEps0.toWellOrderModel modelEps0Swapped.toWellOrderModel swap01 :=
        ⟨fun x y => by simp only [WellOrderModel.lt, modelEps0Swapped, swap01_invol],
         fun y => ⟨swap01 y, swap01_invol y⟩⟩
      intro t
      refine ⟨swap01 (cnfToNat t), ?_⟩
      rw [codeAux_iso modelEps0 modelEps0Swapped swap01 hiso, modelEps0_code_eq, natToCnf_cnfToNat]
    · exact ⟨swap01, fun x y => by simp only [WellOrderModel.lt, modelEps0Swapped, swap01_invol],
             fun y => ⟨swap01 y, swap01_invol y⟩⟩
  · refine ⟨modelOmega, cnfOmegaPow (cnfOmegaPow cnfZero), ?_⟩
    intro x
    have h0 : codeAux modelOmega 0 = cnfZero := codeAux_zero modelOmega
    have hlt : cnfLt (codeAux modelOmega x) (cnfOmegaPow (cnfOmegaPow cnfZero)) := by
      induction x with
      | zero => rw [h0]; rfl
      | succ k ih =>
        have hadd : modelOmega.isAdd 1 k (k + 1) = true := by simp [modelOmega]; omega
        have hp : modelOmega.isOmegaPow 0 1 = true := by simp [modelOmega]
        rw [codeAux_add_omegaPow modelOmega 0 1 k (k + 1) hp hadd, h0]
        exact cnfAdd_principal (cnfOmegaPow cnfZero) (cnfOmegaPow cnfZero) (codeAux modelOmega k)
          (cnf_lt_omegaPow (cnfOmegaPow cnfZero)) ih
    intro heq
    rw [heq] at hlt
    simp [cnfLt, preLt_irrefl] at hlt

end OMA_mo_476196

theorem OMA.solution : type_of% @OMA.S_mo_476196.main :=
  ⟨OMA_mo_476196.wo_inflationary, OMA_mo_476196.wo_iso_unique,
   OMA_mo_476196.succ_omega_iso, OMA_mo_476196.part2_obstruction,
   ⟨OMA_mo_476196.cnfLt_wf, OMA_mo_476196.cnf_lt_omegaPow⟩,
   OMA_mo_476196.part4_full⟩
