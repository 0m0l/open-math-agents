import OMAStatements.S_nondeterministic_tree_index

open OMA.S_nondeterministic_tree_index

namespace OMAPf

/-! ## Semantic invariance lemmas -/

theorem accepts_of_pattern {s m : ℕ} (N N' : Aut s m) (h1 : N.1 = N'.1)
    (h2 : ∀ e, e ∈ N.2.2 → e ∈ N'.2.2)
    (hle : ∀ q q', N.2.1 q ≤ N.2.1 q' → N'.2.1 q ≤ N'.2.1 q')
    (hpar : ∀ q, N'.2.1 q % 2 = N.2.1 q % 2) (t : List Bool → Fin s) :
    Accepts N t → Accepts N' t := by
  unfold Accepts IsRun IsAccepting
  intro h
  obtain ⟨ρ, ⟨hr0, hr⟩, hacc⟩ := h
  refine ⟨ρ, ⟨hr0.trans h1, fun v => h2 _ (hr v)⟩, ?_⟩
  intro x
  obtain ⟨c, hc, hev, hfr⟩ := hacc x
  obtain ⟨k0, hk0⟩ := hfr.exists
  refine ⟨N'.2.1 (ρ (List.ofFn fun i : Fin k0 => x i)), ?_, ?_, ?_⟩
  · rw [Nat.even_iff] at hc ⊢
    rw [hpar, hk0]
    exact hc
  · exact hev.mono fun k hk => hle _ _ (hk.trans hk0.symm.le)
  · exact hfr.mono fun k hk =>
      le_antisymm (hle _ _ (hk.trans hk0.symm).le) (hle _ _ (hk0.trans hk.symm).le)

theorem accepts_congr {s m : ℕ} (N N' : Aut s m) (h1 : N.1 = N'.1)
    (h2 : ∀ e, e ∈ N.2.2 ↔ e ∈ N'.2.2)
    (hle : ∀ q q', N.2.1 q ≤ N.2.1 q' ↔ N'.2.1 q ≤ N'.2.1 q')
    (hpar : ∀ q, N'.2.1 q % 2 = N.2.1 q % 2) (t : List Bool → Fin s) :
    Accepts N t ↔ Accepts N' t :=
  ⟨accepts_of_pattern N N' h1 (fun e => (h2 e).1) (fun q q' => (hle q q').1) hpar t,
   accepts_of_pattern N' N h1.symm (fun e => (h2 e).2) (fun q q' => (hle q q').2)
     (fun q => (hpar q).symm) t⟩

theorem hasIndex_congr {s n n' : ℕ} (M : Aut s n) (M' : Aut s n')
    (h : ∀ t, Accepts M t ↔ Accepts M' t) (lo hi : ℕ) :
    HasIndex M lo hi ↔ HasIndex M' lo hi := by
  unfold HasIndex
  constructor
  · rintro ⟨m, N, hN, hA⟩
    exact ⟨m, N, hN, fun t => (hA t).trans (h t)⟩
  · rintro ⟨m, N, hN, hA⟩
    exact ⟨m, N, hN, fun t => (hA t).trans (h t).symm⟩

theorem hasIndex_shift {s n : ℕ} (M : Aut s n) (lo hi j : ℕ) :
    HasIndex M (lo + 2 * j) (hi + 2 * j) ↔ HasIndex M lo hi := by
  unfold HasIndex
  constructor
  · rintro ⟨m, N, hN, hA⟩
    refine ⟨m, (N.1, fun q => N.2.1 q - 2 * j, N.2.2), ?_, ?_⟩
    · intro q
      have hq := Finset.mem_Icc.1 (hN q)
      rw [Finset.mem_Icc]
      dsimp only
      omega
    · intro t
      rw [← hA t]
      refine accepts_congr _ _ ?_ ?_ ?_ ?_ t
      · rfl
      · intro e
        exact Iff.rfl
      · intro q q'
        have hq := Finset.mem_Icc.1 (hN q)
        have hq' := Finset.mem_Icc.1 (hN q')
        dsimp only
        constructor <;> intro hh <;> omega
      · intro q
        have hq := Finset.mem_Icc.1 (hN q)
        dsimp only
        omega
  · rintro ⟨m, N, hN, hA⟩
    refine ⟨m, (N.1, fun q => N.2.1 q + 2 * j, N.2.2), ?_, ?_⟩
    · intro q
      have hq := Finset.mem_Icc.1 (hN q)
      rw [Finset.mem_Icc]
      dsimp only
      omega
    · intro t
      rw [← hA t]
      refine accepts_congr _ _ ?_ ?_ ?_ ?_ t
      · rfl
      · intro e
        exact Iff.rfl
      · intro q q'
        dsimp only
        constructor <;> intro hh <;> omega
      · intro q
        dsimp only
        omega

theorem hasIndex_shift' {s n : ℕ} (M : Aut s n) {lo hi lo0 hi0 : ℕ} (j : ℕ)
    (h1 : lo = lo0 + 2 * j) (h2 : hi = hi0 + 2 * j) :
    HasIndex M lo hi ↔ HasIndex M lo0 hi0 := by
  subst h1 h2
  exact hasIndex_shift M lo0 hi0 j

theorem not_hasIndex_of_lt {s n : ℕ} (M : Aut s n) {lo hi : ℕ} (h : hi < lo) :
    ¬ HasIndex M lo hi := by
  rintro ⟨m, N, hN, -⟩
  have := Finset.mem_Icc.1 (hN N.1)
  omega

def rk {n : ℕ} (p : Fin n → ℕ) (v : ℕ) : ℕ :=
  (Finset.univ.filter fun q' : Fin n => p q' < v).card

theorem rk_lt {n : ℕ} (p : Fin n → ℕ) (q : Fin n) : rk p (p q) < n := by
  unfold rk
  have hs : (Finset.univ.filter fun q' : Fin n => p q' < p q) ⊂ Finset.univ := by
    rw [Finset.filter_ssubset]
    exact ⟨q, Finset.mem_univ _, lt_irrefl _⟩
  have := Finset.card_lt_card hs
  simpa using this

theorem rk_mono {n : ℕ} (p : Fin n → ℕ) (q q' : Fin n) (h : p q < p q') :
    rk p (p q) < rk p (p q') := by
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨q, by simp [h], by simp⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans h

theorem hasIndex_of_wide {s n : ℕ} (M : Aut s n) {lo hi : ℕ} (h : lo + 2 * n ≤ hi) :
    HasIndex M lo hi := by
  refine ⟨n, (M.1, fun q => lo + 2 * rk M.2.1 (M.2.1 q) + (M.2.1 q + lo) % 2, M.2.2), ?_, ?_⟩
  · intro q
    have := rk_lt M.2.1 q
    rw [Finset.mem_Icc]
    dsimp only
    omega
  · intro t
    refine accepts_congr _ _ ?_ ?_ ?_ ?_ t
    · rfl
    · intro e
      exact Iff.rfl
    · intro q q'
      dsimp only
      rcases lt_trichotomy (M.2.1 q) (M.2.1 q') with hlt | heq | hgt
      · have := rk_mono M.2.1 q q' hlt
        constructor <;> intro hh <;> omega
      · have : rk M.2.1 (M.2.1 q) = rk M.2.1 (M.2.1 q') := by rw [heq]
        constructor <;> intro hh <;> omega
      · have := rk_mono M.2.1 q' q hgt
        constructor <;> intro hh <;> omega
    · intro q
      dsimp only
      omega

theorem mod2_eq_of_iff {a b : ℕ} (h : a % 2 = 0 ↔ b % 2 = 0) : a % 2 = b % 2 := by
  by_cases ha : a % 2 = 0
  · have hb := h.1 ha
    omega
  · have hb : ¬ b % 2 = 0 := fun hb => ha (h.2 hb)
    omega

/-! ## The finite key -/

abbrev Key (s n : ℕ) :=
  Fin n × (Fin n → Fin n → Bool) × (Fin n → Bool) × (Fin n → Fin s → Fin n → Fin n → Bool) ×
    Bool × Bool × (Fin (2 * n) → Bool)

def key {s n : ℕ} (x : Aut s n × ℕ × ℕ) : Key s n :=
  (x.1.1, fun q q' => decide (x.1.2.1 q ≤ x.1.2.1 q'), fun q => decide (x.1.2.1 q % 2 = 0),
    fun q a q0 q1 => decide ((q, a, q0, q1) ∈ x.1.2.2), decide (x.2.1 % 2 = 0),
    decide (x.2.1 ≤ x.2.2), fun w => decide (x.2.2 - x.2.1 = (w : ℕ)))

theorem key_inv {s n : ℕ} (M M' : Aut s n) (lo hi lo' hi' : ℕ)
    (hk : key (M, lo, hi) = key (M', lo', hi')) :
    HasIndex M lo hi ↔ HasIndex M' lo' hi' := by
  unfold key at hk
  simp only [Prod.mk.injEq] at hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hk
  have h2' : ∀ q q', M.2.1 q ≤ M.2.1 q' ↔ M'.2.1 q ≤ M'.2.1 q' := by
    intro q q'
    have := congrFun (congrFun h2 q) q'
    exact decide_eq_decide.1 this
  have h3' : ∀ q, M'.2.1 q % 2 = M.2.1 q % 2 := by
    intro q
    have := congrFun h3 q
    exact (mod2_eq_of_iff (decide_eq_decide.1 this)).symm
  have h4' : ∀ e, e ∈ M.2.2 ↔ e ∈ M'.2.2 := by
    rintro ⟨q, a, q0, q1⟩
    have := congrFun (congrFun (congrFun (congrFun h4 q) a) q0) q1
    exact decide_eq_decide.1 this
  have h5' : lo % 2 = lo' % 2 := mod2_eq_of_iff (decide_eq_decide.1 h5)
  have h6' : lo ≤ hi ↔ lo' ≤ hi' := decide_eq_decide.1 h6
  have h7' : ∀ w : Fin (2 * n), hi - lo = (w : ℕ) ↔ hi' - lo' = (w : ℕ) := by
    intro w
    have := congrFun h7 w
    exact decide_eq_decide.1 this
  have hM : HasIndex M lo hi ↔ HasIndex M' lo hi :=
    hasIndex_congr M M' (fun t => accepts_congr M M' h1 h4' h2' h3' t) lo hi
  refine hM.trans ?_
  by_cases hle : lo ≤ hi
  · have hle' : lo' ≤ hi' := h6'.1 hle
    by_cases hw : hi - lo < 2 * n
    · have hd : hi' - lo' = hi - lo := (h7' ⟨hi - lo, hw⟩).1 rfl
      have k1 : HasIndex M' lo hi ↔ HasIndex M' (lo % 2) (lo % 2 + (hi - lo)) :=
        hasIndex_shift' M' (lo / 2) (by omega) (by omega)
      have k2 : HasIndex M' lo' hi' ↔ HasIndex M' (lo % 2) (lo % 2 + (hi - lo)) :=
        hasIndex_shift' M' (lo' / 2) (by omega) (by omega)
      rw [k1, k2]
    · have hw' : ¬ hi' - lo' < 2 * n := by
        intro hw'
        have := (h7' ⟨hi' - lo', hw'⟩).2 rfl
        omega
      exact iff_of_true (hasIndex_of_wide M' (by omega)) (hasIndex_of_wide M' (by omega))
  · have hle' : ¬ lo' ≤ hi' := fun hh => hle (h6'.2 hh)
    exact iff_of_false (not_hasIndex_of_lt M' (by omega)) (not_hasIndex_of_lt M' (by omega))

/-! ## Primitive recursiveness of the key -/

theorem finfun {α σ : Type*} [Primcodable α] [Primcodable σ] {k : ℕ} {g : α → Fin k → σ}
    (h : ∀ i, Primrec fun a => g a i) : Primrec g := by
  have h2 : Primrec₂ (fun (i : Fin k) (a : α) => g a i) := Primrec.fin_curry₁.2 h
  exact Primrec.fin_curry.2 h2.swap

section
variable {s n : ℕ}

theorem prio_app (q : Fin n) : Primrec fun x : Aut s n × ℕ × ℕ => x.1.2.1 q :=
  (Primrec.fin_app.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.const q)).of_eq fun _ => rfl

theorem p_init : Primrec fun x : Aut s n × ℕ × ℕ => x.1.1 :=
  Primrec.fst.comp Primrec.fst

theorem p_order :
    Primrec fun x : Aut s n × ℕ × ℕ => fun q q' : Fin n => decide (x.1.2.1 q ≤ x.1.2.1 q') :=
  finfun fun q => finfun fun q' => Primrec.nat_le.decide.comp (prio_app q) (prio_app q')

theorem p_par :
    Primrec fun x : Aut s n × ℕ × ℕ => fun q : Fin n => decide (x.1.2.1 q % 2 = 0) :=
  finfun fun q => (Primrec.eq (α := ℕ)).decide.comp
    (Primrec.nat_mod.comp (prio_app q) (Primrec.const 2)) (Primrec.const 0)

theorem p_mem (e : Fin n × Fin s × Fin n × Fin n) :
    Primrec fun x : Aut s n × ℕ × ℕ => decide (e ∈ x.1.2.2) := by
  have hL : Primrec fun x : Aut s n × ℕ × ℕ => x.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  refine (Primrec.nat_lt.decide.comp (Primrec.list_idxOf.comp (Primrec.const e) hL)
    (Primrec.list_length.comp hL)).of_eq ?_
  intro x
  simp [List.idxOf_lt_length_iff]

theorem p_trans :
    Primrec fun x : Aut s n × ℕ × ℕ =>
      fun (q : Fin n) (a : Fin s) (q0 q1 : Fin n) => decide ((q, a, q0, q1) ∈ x.1.2.2) :=
  finfun fun q => finfun fun a => finfun fun q0 => finfun fun q1 => p_mem (q, a, q0, q1)

theorem p_lo : Primrec fun x : Aut s n × ℕ × ℕ => decide (x.2.1 % 2 = 0) :=
  (Primrec.eq (α := ℕ)).decide.comp
    (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2)) (Primrec.const 0)

theorem p_le : Primrec fun x : Aut s n × ℕ × ℕ => decide (x.2.1 ≤ x.2.2) :=
  Primrec.nat_le.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

theorem p_w :
    Primrec fun x : Aut s n × ℕ × ℕ => fun w : Fin (2 * n) => decide (x.2.2 - x.2.1 = (w : ℕ)) :=
  finfun fun w => (Primrec.eq (α := ℕ)).decide.comp
    (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
    (Primrec.const (w : ℕ))

theorem key_primrec : Primrec (key : Aut s n × ℕ × ℕ → Key s n) :=
  p_init.pair (p_order.pair (p_par.pair (p_trans.pair (p_lo.pair (p_le.pair p_w)))))

end

end OMAPf

theorem OMA.solution : type_of% @OMA.S_nondeterministic_tree_index.main := by
  intro s n
  refine ⟨fun x => @decide (∃ y : Aut s n × ℕ × ℕ, OMAPf.key y = OMAPf.key x ∧
      HasIndex y.1 y.2.1 y.2.2) (Classical.dec _), ?_, ?_⟩
  · exact ((Primrec.dom_finite (fun k : OMAPf.Key s n => @decide (∃ y : Aut s n × ℕ × ℕ,
      OMAPf.key y = k ∧ HasIndex y.1 y.2.1 y.2.2) (Classical.dec _))).comp
      OMAPf.key_primrec).to_comp
  · intro M lo hi
    constructor
    · intro h
      obtain ⟨⟨M', lo', hi'⟩, hy, hY⟩ := @of_decide_eq_true (∃ y : Aut s n × ℕ × ℕ,
        OMAPf.key y = OMAPf.key (M, lo, hi) ∧ HasIndex y.1 y.2.1 y.2.2) (Classical.dec _) h
      exact (OMAPf.key_inv M' M lo' hi' lo hi hy).1 hY
    · intro h
      exact @decide_eq_true (∃ y : Aut s n × ℕ × ℕ,
        OMAPf.key y = OMAPf.key (M, lo, hi) ∧ HasIndex y.1 y.2.1 y.2.2) (Classical.dec _)
        ⟨(M, lo, hi), rfl, h⟩
