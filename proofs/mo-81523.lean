import OMAStatements.S_mo_81523

open OMA.S_mo_81523

namespace OMA.P_mo_81523

open Finset

variable {X : Type} [Fintype X]

lemma step_iff (f : X → Bool) (r : X → X → Bool) (p : X → Bool) (n : ℕ) (x : X) :
    finiteWithin f r p (n+1) x = true ↔ f x = true ∨
      if p x then ∃ y, r x y = true ∧ finiteWithin f r p n y = true
      else (∃ y, r x y = true) ∧ ∀ y, r x y = true → finiteWithin f r p n y = true := by
  rw [finiteWithin, Bool.or_eq_true]
  by_cases ht : p x = true <;> simp only [ht, Bool.false_eq_true, if_true, if_false, decide_eq_true_eq]

lemma mono_step (f : X → Bool) (r : X → X → Bool) (p : X → Bool) (n : ℕ) :
    ∀ x, finiteWithin f r p n x = true → finiteWithin f r p (n+1) x = true := by
  induction n with
  | zero =>
    intro x h
    exact (step_iff f r p 0 x).mpr (Or.inl h)
  | succ n ih =>
    intro x h
    rw [step_iff] at h ⊢
    by_cases ht : p x = true <;> simp only [ht, if_true, if_false] at h ⊢
    all_goals aesop

lemma stable_step (f : X → Bool) (r : X → X → Bool) (p : X → Bool) (n : ℕ)
    (h : finiteWithin f r p n = finiteWithin f r p (n+1)) :
    finiteWithin f r p (n+1) = finiteWithin f r p (n+2) := by
  funext x
  have he : finiteWithin f r p (n+1) x = true ↔ finiteWithin f r p (n+2) x = true := by
    rw [step_iff, step_iff]
    rw [h]
  cases h1 : finiteWithin f r p (n+1) x <;> cases h2 : finiteWithin f r p (n+2) x <;> simp [h1,h2] at he ⊢

lemma saturation (f : X → Bool) (r : X → X → Bool) (p : X → Bool) :
    finiteWithin f r p (Fintype.card X) = finiteWithin f r p (Fintype.card X + 1) := by
  classical
  let w (n : ℕ) := (univ : Finset X).filter (fun x => finiteWithin f r p n x = true)
  have sub (n : ℕ) : w n ⊆ w (n+1) := by
    intro x hx
    simp only [w, mem_filter, mem_univ, true_and] at hx ⊢
    exact mono_step f r p n x hx
  have eqw (n : ℕ) (h : w n = w (n+1)) :
      finiteWithin f r p n = finiteWithin f r p (n+1) := by
    funext x
    have hx : x ∈ w n ↔ x ∈ w (n+1) := by rw [h]
    simp only [w, mem_filter, mem_univ, true_and] at hx
    cases h1 : finiteWithin f r p n x <;> cases h2 : finiteWithin f r p (n+1) x <;> simp [h1, h2] at hx ⊢
  by_contra hn
  have count (n : ℕ) (hle : n ≤ Fintype.card X + 1) : n ≤ (w n).card := by
    induction n with
    | zero => omega
    | succ n ih =>
      have neq : w n ≠ w (n+1) := by
        intro h
        apply hn
        have hprop (k : ℕ) : finiteWithin f r p (n+k) = finiteWithin f r p (n+k+1) := by
          induction k with
          | zero => simpa using eqw n h
          | succ k ih => exact stable_step f r p (n+k) ih
        have hnle : n ≤ Fintype.card X := by omega
        simpa [Nat.add_sub_of_le hnle] using hprop (Fintype.card X - n)
      have hc := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub n, neq⟩)
      have hi := ih (by omega)
      omega
  have h := count (Fintype.card X+1) le_rfl
  have h' := card_le_univ (w (Fintype.card X+1))
  omega

lemma least_none (p : ℕ → Bool) (n : ℕ) :
    least p n = none ↔ ∀ j ≤ n, p j = false := by
  induction n with
  | zero => simp [least]
  | succ n ih =>
    rw [least]
    cases h : least p n with
    | none =>
      have hh := ih.mp h
      cases hp : p (n+1) <;> simp [hp]
      · intro j hj
        by_cases hj' : j ≤ n
        · exact hh j hj'
        · have : j = n+1 := by omega
          simpa [this] using hp
      · exact ⟨n+1, le_rfl, hp⟩
    | some k =>
      simp only [reduceCtorEq, false_iff]
      intro hh
      have he := ih.mpr (fun j hj => hh j (by omega))
      rw [h] at he
      contradiction

lemma least_spec (p : ℕ → Bool) (n t : ℕ) :
    least p n = some t ↔ t ≤ n ∧ p t = true ∧ ∀ j < t, p j = false := by
  induction n generalizing t with
  | zero =>
    cases t <;> cases hp : p 0 <;> simp [least, hp]
  | succ n ih =>
    simp only [least]
    cases h : least p n with
    | none =>
      have hn := (least_none p n).mp h
      cases hp : p (n+1) <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff]
      · rintro ⟨ht, ht', _⟩
        by_cases ht0 : t ≤ n
        · simp [hn t ht0] at ht'
        · have : t = n+1 := by omega
          simp [this, hp] at ht'
      · constructor
        · intro ht; subst t; exact ⟨le_rfl, hp, fun j hj => hn j (by omega)⟩
        · rintro ⟨ht, ht', _⟩
          by_contra ht0
          have : t ≤ n := by omega
          simp [hn t this] at ht'
    | some k =>
      have hk := (ih k).mp h
      simp only [Option.some.injEq]
      constructor
      · intro e; subst t; exact ⟨by omega, hk.2⟩
      · rintro ⟨ht, hp, hm⟩
        rcases lt_trichotomy k t with hlt | he | hgt
        · simp [hm k hlt] at hk
        · exact he
        · simp [hk.2.2 t hgt] at hp

variable {V : Type} [Fintype V] [DecidableEq V]

lemma point_le (p : Position V) (v : V) : p v ≤ total p :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)

lemma cap_le (beats : ℕ → ℕ → Bool) (x : Raw V) (v : V) :
    capture beats x v ≤ x.1.2 v := by
  unfold capture; split <;> omega

lemma cap_total (beats : ℕ → ℕ → Bool) (x : Raw V) :
    total (capture beats x) ≤ total x.1.2 :=
  sum_le_sum (fun v _ => cap_le beats x v)

lemma moved_total (p : Position V) (f : Flow V) (h : ∀ v, outgoing f v ≤ p v) :
    total (moved p f) = total p := by
  have e : (∑ v, outgoing f v) = ∑ v, incoming f v := by
    unfold outgoing incoming; rw [sum_comm]
  have hsum : (∑ v, (p v - outgoing f v)) + ∑ v, outgoing f v = ∑ v, p v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => Nat.sub_add_cancel (h v))
  simpa only [total, moved, sum_add_distrib, ← e] using hsum

variable {a b : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → WithTop ℕ)
    (B : ℕ → ℕ → Bool)

lemma budget_next {x y : Raw V} (hx : Budget a b x) (h : Next G c B x y) :
    Budget a b y := by
  obtain ⟨_, f, hf, rfl⟩ := h
  have hc := cap_total B x
  have h1 := hx.1
  have h2 := hx.2
  cases ht : x.2
  · have hf' := hf.2.2.1
    simp [available, ht] at hf'
    simp [Budget, after, ht, moved_total _ _ hf', h1, hc.trans h2]
  · have hf' := hf.2.2.1
    simp [available, ht] at hf'
    simp [Budget, after, ht, moved_total _ _ hf', h1, hc.trans h2]

lemma dec_enc (x : Raw V) (hx : Budget a b x) : decode (encode a b x hx) = x := by
  obtain ⟨⟨s,r⟩,t⟩ := x; rfl

lemma lookup_capture (x : Raw V) (hx : Budget a b x) :
    capture (lookup (tableOf B a b)) x = capture B x := by
  funext v
  have hs := (point_le x.1.1 v).trans hx.1
  have hr := (point_le x.1.2 v).trans hx.2
  simp [capture, lookup, tableOf, Nat.lt_succ_of_le hs, Nat.lt_succ_of_le hr]

lemma finish_iff (x : State V a b) :
    finiteFinish (tableOf B a b) x = true ↔ eliminated B (decode x) := by
  unfold finiteFinish
  rw [decide_eq_true_eq]
  simp only [eliminated, capture, decode, tableOf]
  apply forall_congr'
  intro v
  have aux (c : Bool) (n : ℕ) : c = true ∨ n = 0 ↔ (if c = true then 0 else n) = 0 := by
    cases c <;> simp
  exact aux _ _

lemma next_iff (x y : State V a b) (hx : Budget a b (decode x)) :
    finiteNext G c (tableOf B a b) x y = true ↔ Next G c B (decode x) (decode y) := by
  have he := lookup_capture B (decode x) hx
  simp only [finiteNext, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, flowLegal]
  have hn : finiteFinish (tableOf B a b) x = false ↔ ¬ eliminated B (decode x) := by
    rw [← finish_iff B x]; cases finiteFinish (tableOf B a b) x <;> simp
  rw [hn]
  unfold Next
  simp only [available, after, he, decide_eq_true_eq]
  constructor
  · rintro ⟨h, k, hk, hy⟩
    exact ⟨h, _, hk, hy⟩
  · rintro ⟨h, f, hf, hy⟩
    have hb (u v : V) : f u v < a+b+1 := by
      have hfv : f u v ≤ outgoing f u := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
      have hu := hf.2.2.1 u
      have hs := (point_le (decode x).1.1 u).trans hx.1
      have hr := (cap_le B (decode x) u).trans ((point_le (decode x).1.2 u).trans hx.2)
      unfold available at hu
      split at hu <;> omega
    exact ⟨h, fun u v => ⟨f u v, hb u v⟩, hf, hy⟩

lemma simulation (n : ℕ) (x : State V a b) (hx : Budget a b (decode x)) :
    finiteWithin (finiteFinish (tableOf B a b)) (finiteNext G c (tableOf B a b)) Prod.snd n x = true ↔
      WinsWithin G c B n (decode x) := by
  induction n generalizing x with
  | zero => exact finish_iff B x
  | succ n ih =>
    simp only [finiteWithin, Within, Bool.or_eq_true, finish_iff B]
    change _ ↔ eliminated B (decode x) ∨ (if x.2 then _ else _)
    have hn (y : State V a b) := next_iff G c B x y hx
    have hb (y : State V a b) (h : Next G c B (decode x) (decode y)) := budget_next G c B hx h
    have lift (y : Raw V) (h : Next G c B (decode x) y) :
        ∃ z : State V a b, decode z = y := ⟨_, dec_enc y (budget_next G c B hx h)⟩
    cases ht : x.2 <;> simp only [ht, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    all_goals simp only [hn]
    all_goals constructor <;> intro h
    all_goals rcases h with h | h
    all_goals try exact Or.inl h
    · right
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy⟩ := h.1; exact ⟨decode y, hy⟩
      · intro y hy
        obtain ⟨z, rfl⟩ := lift y hy
        exact (ih z (hb z hy)).mp (h.2 z hy)
    · right
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy⟩ := h.1
        obtain ⟨z, rfl⟩ := lift y hy
        exact ⟨z, hy⟩
      · intro z hz
        exact (ih z (hb z hz)).mpr (h.2 _ hz)
    · right
      obtain ⟨y, hy, hw⟩ := h
      exact ⟨decode y, hy, (ih y (hb y hy)).mp hw⟩
    · right
      obtain ⟨y, hy, hw⟩ := h
      obtain ⟨z, rfl⟩ := lift y hy
      exact ⟨z, hy, (ih z (hb z hy)).mpr hw⟩

end OMA.P_mo_81523

open OMA.P_mo_81523

theorem OMA.solution : type_of% @OMA.S_mo_81523.main := by
  classical
  intro V _ _ G _ c S R x
  let B := exactComparison S R
  let a := total x.1.1
  let b := total x.1.2
  let z : State V a b := encode a b x ⟨le_rfl, le_rfl⟩
  let f := finiteFinish (V := V) (tableOf B a b)
  let r := finiteNext G c (tableOf B a b)
  let w := finiteWithin f r Prod.snd
  let N := Fintype.card (State V a b)
  have stable : w N = w (N+1) := saturation f r Prod.snd
  have stableAll (k : ℕ) : w (N+k) = w N := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep (j : ℕ) : w (N+j) = w (N+j+1) := by
        induction j with
        | zero => simpa using stable
        | succ j ih => exact stable_step f r Prod.snd (N+j) ih
      exact (hstep k).symm.trans ih
  have sim (n : ℕ) : w n z = true ↔ WinsWithin G c B n x := by
    have hz : decode z = x := dec_enc x _
    have hb : Budget a b (decode z) := by rw [hz]; exact ⟨le_rfl, le_rfl⟩
    simpa only [hz] using simulation G c B n z hb
  change (∀ t, least (fun n => w n z) N = some t ↔ _) ∧ (least (fun n => w n z) N = none ↔ _)
  have bound (t : ℕ) (ht : WinsWithin G c B t x) (hm : ∀ j < t, ¬ WinsWithin G c B j x) : t ≤ N := by
    by_contra h
    have eq : w t = w N := by
      simpa [Nat.add_sub_of_le (show N ≤ t by omega)] using stableAll (t-N)
    exact hm N (by omega) (sim N |>.mp (by rw [← eq]; exact (sim t).mpr ht))
  have spec (t : ℕ) : least (fun n => w n z) N = some t ↔
      WinsWithin G c B t x ∧ ∀ j < t, ¬ WinsWithin G c B j x := by
    rw [least_spec]
    simp only [← sim, Bool.eq_false_iff]
    exact ⟨fun h => h.2, fun h => ⟨bound t ((sim t).mp h.1) (fun j hj hw => h.2 j hj ((sim j).mpr hw)), h⟩⟩
  refine ⟨spec, ?_⟩
  constructor
  · intro hn
    have hno : ¬ WinsWithin G c B N x := by
      intro h
      let Q := fun n => WinsWithin G c B n x
      have he : ∃ n, Q n := ⟨N,h⟩
      have hh := (spec (Nat.find he)).mpr ⟨Nat.find_spec he, fun j hj => Nat.find_min he hj⟩
      rw [hn] at hh
      contradiction
    refine ⟨fun y => Budget a b y ∧ ¬ WinsWithin G c B N y, ⟨⟨le_rfl, le_rfl⟩, hno⟩, ?_⟩
    intro y ⟨hy, hny⟩
    have hs : WinsWithin G c B N y ↔ WinsWithin G c B (N+1) y := by
      have hz := dec_enc y hy
      have hb : Budget a b (decode (encode a b y hy)) := by rw [hz]; exact hy
      simpa only [hz, ← stable] using (simulation G c B N (encode a b y hy) hb).symm.trans
        ((show w N (encode a b y hy) = true ↔ w (N+1) (encode a b y hy) = true by rw [stable]).trans
          (simulation G c B (N+1) (encode a b y hy) hb))
    have hn' := fun h => hny (hs.mpr h)
    simp only [Within] at hn'
    refine ⟨fun h => hn' (Or.inl h), ?_⟩
    cases ht : y.2 <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at hn' ⊢
    · by_cases he : ∃ z, Next G c B y z
      · right
        by_contra hc
        apply hn'
        right
        exact ⟨he, fun z hz => by
          by_contra hh
          exact hc ⟨z,hz,budget_next G c B hy hz,hh⟩⟩
      · exact Or.inl he
    · intro z hz
      exact ⟨budget_next G c B hy hz, fun hw => hn' (Or.inr ⟨z,hz,hw⟩)⟩
  · rintro ⟨safe, hx, hs⟩
    have hn (n : ℕ) : ∀ y, safe y → ¬ WinsWithin G c B n y := by
      induction n with
      | zero => intro y hy; exact (hs y hy).1
      | succ n ih =>
        intro y hy hw
        obtain ⟨he, hr⟩ := hs y hy
        simp only [Within] at hw
        rcases hw with hw | hw
        · exact he hw
        · cases ht : y.2 <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at hr hw
          · rcases hr with hn | ⟨z,hz,hz'⟩
            · exact hn hw.1
            · exact ih z hz' (hw.2 z hz)
          · obtain ⟨z,hz,hw⟩ := hw
            exact ih z (hr z hz) hw
    cases h : least (fun n => w n z) N with
    | none => rfl
    | some t => exact False.elim (hn t x hx ((spec t).mp h).1)
