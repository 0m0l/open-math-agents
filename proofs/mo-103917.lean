import OMAStatements.S_mo_103917

namespace OMA_Helpers

open OMA.S_mo_103917
open SetFormula

variable {M : Type} (E : M → M → Prop)

def nf (a : SetFormula) : SetFormula := .imp a .falsum
def cf (a b : SetFormula) : SetFormula := nf (.imp a (nf b))
def df (a b : SetFormula) : SetFormula := .imp (nf a) b
def bf (a b : SetFormula) : SetFormula := cf (.imp a b) (.imp b a)
def ef (a : SetFormula) : SetFormula := nf (.all (nf a))

@[simp] theorem rz_nf (a : SetFormula) (v : ℕ → M) :
    Realize E (nf a) v ↔ ¬ Realize E a v := Iff.rfl

@[simp] theorem rz_cf (a b : SetFormula) (v : ℕ → M) :
    Realize E (cf a b) v ↔ Realize E a v ∧ Realize E b v := by
  classical
  simp only [cf, rz_nf, Realize]
  tauto

@[simp] theorem rz_df (a b : SetFormula) (v : ℕ → M) :
    Realize E (df a b) v ↔ Realize E a v ∨ Realize E b v := by
  classical
  simp only [df, Realize, nf]
  tauto

@[simp] theorem rz_bf (a b : SetFormula) (v : ℕ → M) :
    Realize E (bf a b) v ↔ (Realize E a v ↔ Realize E b v) := by
  simp only [bf, rz_cf, Realize]
  tauto

@[simp] theorem rz_ef (a : SetFormula) (v : ℕ → M) :
    Realize E (ef a) v ↔ ∃ x, Realize E a (scons x v) := by
  classical
  simp only [ef, rz_nf, Realize, not_forall, not_not]

@[simp] theorem sc0 {A : Type} (x : A) (v : ℕ → A) : scons x v 0 = x := rfl
@[simp] theorem scs {A : Type} (x : A) (v : ℕ → A) (i : ℕ) :
    scons x v (i + 1) = v i := rfl

def up (r : ℕ → ℕ) : ℕ → ℕ := scons 0 (fun i => r i + 1)

def rn (r : ℕ → ℕ) : SetFormula → SetFormula
  | .mem i j => .mem (r i) (r j)
  | .eq i j => .eq (r i) (r j)
  | .falsum => .falsum
  | .imp a b => .imp (rn r a) (rn r b)
  | .all a => .all (rn (up r) a)

@[simp] theorem rz_rn (a : SetFormula) (r : ℕ → ℕ) (v : ℕ → M) :
    Realize E (rn r a) v ↔ Realize E a (fun i => v (r i)) := by
  induction a generalizing r v with
  | mem | eq | falsum => rfl
  | imp a b ha hb => simp only [rn, Realize, ha, hb]
  | all a ha =>
    simp only [rn, Realize, ha]
    have h (x : M) : (fun i => scons x v (up r i)) = scons x (fun i => v (r i)) := by
      funext i
      cases i <;> rfl
    simp only [h]

theorem fv_rn (a : SetFormula) (r : ℕ → ℕ) (k : ℕ) (hr : ∀ i, r i < k) :
    (rn r a).FreeVarsLt k := by
  induction a generalizing r k with
  | mem | eq => exact ⟨hr _, hr _⟩
  | falsum => trivial
  | imp a b ha hb => exact ⟨ha r k hr, hb r k hr⟩
  | all a ha =>
    apply ha (up r) (k + 1)
    intro i
    cases i with
    | zero => change 0 < k + 1; omega
    | succ i =>
      change r i + 1 < k + 1
      have := hr i
      omega

def span : SetFormula → ℕ
  | .mem i j | .eq i j => max i j + 1
  | .falsum => 0
  | .imp a b => max (span a) (span b)
  | .all a => span a

theorem rz_agree (a : SetFormula) (v w : ℕ → M)
    (h : ∀ i < span a, v i = w i) : Realize E a v ↔ Realize E a w := by
  induction a generalizing v w with
  | mem i j | eq i j =>
    simp only [span] at h
    have hi := h i (by omega)
    have hj := h j (by omega)
    simp only [Realize, hi, hj]
  | falsum => rfl
  | imp a b ha hb =>
    simp only [span] at h
    simp only [Realize, ha v w (fun i hi => h i (by omega)),
      hb v w (fun i hi => h i (by omega))]
  | all a ha =>
    simp only [Realize]
    apply forall_congr'
    intro x
    apply ha
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      apply h i
      change i + 1 < span a at hi
      change i < span a
      omega

def closeF : ℕ → SetFormula → SetFormula
  | 0, a => a
  | k + 1, a => ef (closeF k a)

theorem rz_close (k : ℕ) (a : SetFormula) (v : ℕ → M) :
    Realize E (closeF k a) v ↔
      ∃ w : ℕ → M, (∀ i, w (i + k) = v i) ∧ Realize E a w := by
  induction k generalizing v with
  | zero =>
    simp only [closeF, Nat.add_zero]
    constructor
    · exact fun h => ⟨v, fun _ => rfl, h⟩
    · rintro ⟨w, hw, h⟩
      rwa [funext hw] at h
  | succ k ih =>
    simp only [closeF, rz_ef, ih]
    constructor
    · rintro ⟨x, w, hw, ha⟩
      refine ⟨w, fun i => ?_, ha⟩
      simpa only [Nat.succ_add, Nat.add_succ, scs] using hw (i + 1)
    · rintro ⟨w, hw, ha⟩
      refine ⟨w k, w, ?_, ha⟩
      intro i
      cases i with
      | zero => simp
      | succ i => simpa only [Nat.succ_add, Nat.add_succ, scs] using hw i

def project (j : ℕ) (a : SetFormula) : SetFormula :=
  closeF (max (span a) (j + 1)) (rn (fun i => if i = j then max (span a) (j + 1) else i) a)

theorem rz_project (j : ℕ) (a : SetFormula) (x : M) :
    Realize E (project j a) (fun _ => x) ↔
      ∃ v : ℕ → M, v j = x ∧ Realize E a v := by
  classical
  let k := max (span a) (j + 1)
  change Realize E (closeF k (rn (fun i => if i = j then k else i) a)) (fun _ => x) ↔ _
  simp only [rz_close, rz_rn]
  constructor
  · rintro ⟨w, hw, ha⟩
    exact ⟨_, by simpa using hw 0, ha⟩
  · rintro ⟨v, hv, ha⟩
    let w : ℕ → M := fun i => if i < k then v i else x
    refine ⟨w, fun i => if_neg (by omega), ?_⟩
    refine (rz_agree E a v _ (fun i hi => ?_)).mp ha
    have hik : i < k := lt_of_lt_of_le hi (le_max_left _ _)
    by_cases h : i = j
    · simpa [w, h] using hv
    · simp [w, h, hik]

def upairF (a b p : ℕ) : SetFormula :=
  .all (bf (.mem 0 (p + 1)) (df (.eq 0 (a + 1)) (.eq 0 (b + 1))))

def kpairF (a b p : ℕ) : SetFormula :=
  .all (bf (.mem 0 (p + 1)) (df (upairF (a + 1) (a + 1) 0) (upairF (a + 1) (b + 1) 0)))

def rowF (f n : ℕ) : SetFormula :=
  ef (ef (cf (.mem 0 (f + 2)) (cf (kpairF (n + 2) 1 0) (.mem (n + 2) 1))))

def Row (f n : M) : Prop := ∃ y p, E p f ∧ IsKPair E n y p ∧ E n y

@[simp] theorem rz_upair (a b p : ℕ) (v : ℕ → M) :
    Realize E (upairF a b p) v ↔ IsUPair E (v a) (v b) (v p) := by
  simp only [upairF, Realize, rz_bf, rz_df, sc0, scs, IsUPair]

@[simp] theorem rz_kpair (a b p : ℕ) (v : ℕ → M) :
    Realize E (kpairF a b p) v ↔ IsKPair E (v a) (v b) (v p) := by
  simp only [kpairF, Realize, rz_bf, rz_df, rz_upair, sc0, scs, IsKPair]

@[simp] theorem rz_row (f n : ℕ) (v : ℕ → M) :
    Realize E (rowF f n) v ↔ Row E (v f) (v n) := by
  simp only [rowF, rz_ef, rz_cf, rz_kpair, Realize, sc0, scs, Row]

def numF : ℕ → ℕ → SetFormula
  | 0, i => .all (nf (.mem 0 (i + 1)))
  | k + 1, i => ef (cf (numF k 0)
      (.all (bf (.mem 0 (i + 2)) (df (.mem 0 1) (.eq 0 1)))))

@[simp] theorem rz_num (k i : ℕ) (v : ℕ → M) :
    Realize E (numF k i) v ↔ IsNumeral E k (v i) := by
  induction k generalizing i v with
  | zero => simp only [numF, Realize, rz_nf, sc0, scs, IsNumeral]
  | succ k ih => simp only [numF, rz_ef, rz_cf, ih, IsNumeral, sc0, scs,
      Realize, rz_bf, rz_df]

def diagonal (j : ℕ) (a : SetFormula) : SetFormula :=
  nf (ef (cf (rn (fun _ => 0) (project j a)) (rowF 0 1)))

theorem fv_diagonal (j : ℕ) (a : SetFormula) : (diagonal j a).FreeVarsLt 1 := by
  have h := fv_rn (project j a) (fun _ => 0) 2 (fun _ => by decide)
  have hr : (rowF 0 1).FreeVarsLt 2 := by
    norm_num [rowF, ef, cf, nf, kpairF, upairF, bf, df, FreeVarsLt]
  simpa only [diagonal, nf, ef, cf, FreeVarsLt, and_true] using And.intro h hr

theorem rz_diagonal (j : ℕ) (a : SetFormula) (n : M) :
    Realize E (diagonal j a) (fun _ => n) ↔
      ¬ ∃ v : ℕ → M, Realize E a v ∧ Row E (v j) n := by
  simp only [diagonal, rz_nf, rz_ef, rz_cf, rz_rn, sc0, rz_project, rz_row, scs]
  constructor
  · intro hn h
    obtain ⟨v, hv, hr⟩ := h
    exact hn ⟨v j, ⟨v, rfl, hv⟩, hr⟩
  · intro hn h
    obtain ⟨x, ⟨v, rfl, hv⟩, hr⟩ := h
    exact hn ⟨v, hv, hr⟩

def badF (j : ℕ) (a : SetFormula) : SetFormula :=
  ef (cf (numF a.code 0) (nf (bf (rowF (j + 1) 0) (rn (fun _ => 0) a))))

@[simp] theorem rz_bad (j : ℕ) (a : SetFormula) (v : ℕ → M) :
    Realize E (badF j a) v ↔ ∃ n, IsNumeral E a.code n ∧
      ¬ (Row E (v j) n ↔ Realize E a (fun _ => n)) := by
  simp only [badF, rz_ef, rz_cf, rz_num, sc0, rz_nf, rz_bf, rz_row, scs, rz_rn]

theorem inductive_num (w : M) (hw : IsInductive E w) (k : ℕ) :
    ∃ n, IsNumeral E k n ∧ E n w := by
  induction k with
  | zero => exact hw.1
  | succ k ih =>
    obtain ⟨n, hn, hnw⟩ := ih
    obtain ⟨s, hs, hsw⟩ := hw.2 n hnw
    exact ⟨s, ⟨n, hn, hs⟩, hsw⟩

theorem dense_bad (hi : AxInfinity E) (j : ℕ) (a : SetFormula)
    (ha : ∃ v, Realize E a v) :
    ∃ b, b.FreeVarsLt 1 ∧ ∃ v, Realize E a v ∧ Realize E (badF j b) v := by
  classical
  let b := diagonal j a
  refine ⟨b, fv_diagonal j a, ?_⟩
  obtain ⟨w, hw⟩ := hi
  obtain ⟨n, hn, _⟩ := inductive_num E w hw b.code
  by_cases h : ∃ v : ℕ → M, Realize E a v ∧ Row E (v j) n
  · obtain ⟨v, hv, hr⟩ := h
    refine ⟨v, hv, (rz_bad E j b v).mpr ⟨n, hn, ?_⟩⟩
    exact fun hb => (rz_diagonal E j a n).mp (hb.mp hr) ⟨v, hv, hr⟩
  · obtain ⟨v, hv⟩ := ha
    refine ⟨v, hv, (rz_bad E j b v).mpr ⟨n, hn, ?_⟩⟩
    exact fun hb => h ⟨v, hv, hb.mpr ((rz_diagonal E j a n).mpr h)⟩

theorem code_inj : Function.Injective SetFormula.code := by
  intro a
  induction a with
  | mem i j =>
    intro b h
    cases b <;> simp only [SetFormula.code] at h <;> try omega
    rename_i k l
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp (by omega : Nat.pair i j = Nat.pair k l)
    rfl
  | eq i j =>
    intro b h
    cases b <;> simp only [SetFormula.code] at h <;> try omega
    rename_i k l
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp (by omega : Nat.pair i j = Nat.pair k l)
    rfl
  | falsum =>
    intro b h
    cases b <;> simp only [SetFormula.code] at h <;> first | rfl | omega
  | imp a b ha hb =>
    intro c h
    cases c <;> simp only [SetFormula.code] at h <;> try omega
    rename_i c d
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp
      (by omega : Nat.pair a.code b.code = Nat.pair c.code d.code)
    rw [ha h₁, hb h₂]
  | all a ha =>
    intro b h
    cases b <;> simp only [SetFormula.code] at h <;> try omega
    rename_i c
    rw [ha (by omega : a.code = c.code)]

noncomputable def enumF (k : ℕ) : SetFormula := by
  classical
  exact if h : ∃ a : SetFormula, a.code = k then Classical.choose h else .falsum

theorem enum_code (a : SetFormula) : enumF a.code = a := by
  classical
  unfold enumF
  rw [dif_pos ⟨a, rfl⟩]
  exact code_inj (Classical.choose_spec (show ∃ b : SetFormula, b.code = a.code from ⟨a, rfl⟩))

def instF (i : ℕ) (b : SetFormula) : SetFormula := rn (scons i id) b

@[simp] theorem rz_inst (i : ℕ) (b : SetFormula) (v : ℕ → M) :
    Realize E (instF i b) v ↔ Realize E b (scons (v i) v) := by
  rw [instF, rz_rn]
  have h : (fun k => v (scons i id k)) = scons (v i) v := by
    funext k
    cases k <;> rfl
  rw [h]

def Entails (a b : SetFormula) : Prop := ∀ v, Realize E a v → Realize E b v

theorem entails_refl (a : SetFormula) : Entails E a a := fun _ h => h

theorem entails_trans {a b c : SetFormula} (h : Entails E a b) (h' : Entails E b c) :
    Entails E a c := fun v hv => h' v (h v hv)

abbrev Stage := {a : SetFormula // ∃ v, Realize E a v}

structure Decision (s : Stage E) (p : SetFormula) where
  next : Stage E
  before : Entails E next.val s.val
  verdict : Entails E next.val p ∨ Entails E next.val (nf p)
  witness : ∀ b, p = .all b → Entails E next.val p ∨
    ∃ i, Entails E next.val (nf (instF i b))

theorem decision_exists (s : Stage E) (p : SetFormula) : Nonempty (Decision E s p) := by
  classical
  by_cases hp : ∃ v, Realize E s.val v ∧ Realize E p v
  · have hs : ∃ v, Realize E (cf s.val p) v := by simpa only [rz_cf]
    have h₁ : Entails E (cf s.val p) s.val := fun v h => ((rz_cf E _ _ v).mp h).1
    have h₂ : Entails E (cf s.val p) p := fun v h => ((rz_cf E _ _ v).mp h).2
    exact ⟨⟨⟨_, hs⟩, h₁, Or.inl h₂, fun _ _ => Or.inl h₂⟩⟩
  have hn : Entails E s.val (nf p) := fun v hv h => hp ⟨v, hv, h⟩
  by_cases hall : ∃ b, p = .all b
  · obtain ⟨b, rfl⟩ := hall
    obtain ⟨v, hv⟩ := s.property
    obtain ⟨x, hx⟩ := not_forall.mp (hn v hv)
    let i := max (span s.val) (span b)
    let w : ℕ → M := fun j => if j = i then x else v j
    have hws : Realize E s.val w := by
      refine (rz_agree E s.val v w (fun j hj => ?_)).mp hv
      have hji : j < i := lt_of_lt_of_le hj (le_max_left _ _)
      simp [w, ne_of_lt hji]
    have hwb : Realize E (nf (instF i b)) w := by
      rw [rz_nf, rz_inst]
      refine fun h => hx ((rz_agree E b (scons x v) (scons (w i) w) ?_).mpr h)
      intro j hj
      cases j with
      | zero => simp [w]
      | succ j =>
        have hjb : j < span b := by omega
        have hji : j < i := lt_of_lt_of_le hjb (le_max_right _ _)
        simp [w, ne_of_lt hji]
    let t := cf s.val (nf (instF i b))
    have ht : ∃ v, Realize E t v := ⟨w, (rz_cf E _ _ w).mpr ⟨hws, hwb⟩⟩
    have h₁ : Entails E t s.val := fun u h => ((rz_cf E _ _ u).mp h).1
    have h₂ : Entails E t (nf (instF i b)) := fun u h => ((rz_cf E _ _ u).mp h).2
    refine ⟨⟨⟨t, ht⟩, h₁, Or.inr (entails_trans E h₁ hn), ?_⟩⟩
    intro c hc
    cases hc
    exact Or.inr ⟨i, h₂⟩
  · exact ⟨⟨s, entails_refl E _, Or.inr hn, fun b h => (hall ⟨b, h⟩).elim⟩⟩

structure Step (s : Stage E) (k : ℕ) where
  next : Stage E
  before : Entails E next.val s.val
  verdict : Entails E next.val (enumF k) ∨ Entails E next.val (nf (enumF k))
  witness : ∀ b, enumF k = .all b → Entails E next.val (enumF k) ∨
    ∃ i, Entails E next.val (nf (instF i b))
  bad : ∃ b, b.FreeVarsLt 1 ∧ Entails E next.val (badF k b)

noncomputable def takeStep (hi : AxInfinity E) (s : Stage E) (k : ℕ) : Step E s k :=
  Classical.choice (by
    obtain ⟨d⟩ := decision_exists E s (enumF k)
    obtain ⟨b, hb, v, hv, hvb⟩ := dense_bad E hi k d.next.val d.next.property
    let a := cf d.next.val (badF k b)
    have ha : Realize E a v := (rz_cf E _ _ v).mpr ⟨hv, hvb⟩
    have h₁ : Entails E a d.next.val := fun u h => ((rz_cf E _ _ u).mp h).1
    have h₂ : Entails E a (badF k b) := fun u h => ((rz_cf E _ _ u).mp h).2
    refine ⟨⟨⟨a, ⟨v, ha⟩⟩, entails_trans E h₁ d.before, ?_, ?_, ⟨b, hb, h₂⟩⟩⟩
    · exact d.verdict.imp (entails_trans E h₁) (entails_trans E h₁)
    · intro c hc
      exact (d.witness c hc).imp (entails_trans E h₁) (fun ⟨i, h⟩ => ⟨i, entails_trans E h₁ h⟩))

noncomputable def stages (hi : AxInfinity E) : ℕ → Stage E
  | 0 => ⟨.imp .falsum .falsum, by
    obtain ⟨w, _⟩ := hi
    exact ⟨fun _ => w, id⟩⟩
  | k + 1 => (takeStep E hi (stages hi k) k).next

structure Run where
  seq : ℕ → Stage E
  chain : ∀ k, Entails E (seq (k + 1)).val (seq k).val
  verdict : ∀ p, ∃ k, Entails E (seq k).val p ∨ Entails E (seq k).val (nf p)
  witness : ∀ b, ∃ k, Entails E (seq k).val (.all b) ∨
    ∃ i, Entails E (seq k).val (nf (instF i b))
  bad : ∀ i, ∃ b, b.FreeVarsLt 1 ∧ ∃ k, Entails E (seq k).val (badF i b)

noncomputable def makeRun (hi : AxInfinity E) : Run E where
  seq := stages E hi
  chain k := (takeStep E hi (stages E hi k) k).before
  verdict p := by
    let k := p.code
    have h : enumF k = p := enum_code p
    refine ⟨k + 1, ?_⟩
    simpa only [stages, h] using (takeStep E hi (stages E hi k) k).verdict
  witness b := by
    let k := (SetFormula.all b).code
    have h : enumF k = .all b := enum_code (.all b)
    refine ⟨k + 1, ?_⟩
    simpa only [stages, h] using (takeStep E hi (stages E hi k) k).witness b h
  bad i := by
    obtain ⟨b, hb, h⟩ := (takeStep E hi (stages E hi i) i).bad
    exact ⟨b, hb, i + 1, h⟩

namespace Run

variable {E} (H : Run E)

def Holds (a : SetFormula) : Prop := ∃ k, Entails E (H.seq k).val a

theorem earlier {k l : ℕ} (h : k ≤ l) : Entails E (H.seq l).val (H.seq k).val := by
  induction h with
  | refl => exact entails_refl E _
  | step h ih => exact entails_trans E (H.chain _) ih

theorem holds_valid (a : SetFormula) (h : ∀ v, Realize E a v) : H.Holds a :=
  ⟨0, fun v _ => h v⟩

theorem holds_map {a b : SetFormula} (ha : H.Holds a) (h : Entails E a b) : H.Holds b :=
  let ⟨k, hk⟩ := ha
  ⟨k, entails_trans E hk h⟩

theorem holds_map₂ {a b c : SetFormula} (ha : H.Holds a) (hb : H.Holds b)
    (h : ∀ v, Realize E a v → Realize E b v → Realize E c v) : H.Holds c := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨max k l, fun v hv => h v ?_ ?_⟩
  · exact hk v (H.earlier (le_max_left k l) v hv)
  · exact hl v (H.earlier (le_max_right k l) v hv)

theorem holds_iff {a b : SetFormula} (h : ∀ v, Realize E a v ↔ Realize E b v) :
    H.Holds a ↔ H.Holds b :=
  ⟨fun ha => H.holds_map ha (fun v => (h v).mp),
    fun hb => H.holds_map hb (fun v => (h v).mpr)⟩

theorem not_falsum : ¬ H.Holds .falsum := by
  rintro ⟨k, hk⟩
  obtain ⟨v, hv⟩ := (H.seq k).property
  exact hk v hv

theorem either (a : SetFormula) : H.Holds a ∨ H.Holds (nf a) := by
  obtain ⟨k, hk⟩ := H.verdict a
  exact hk.imp (Exists.intro k) (Exists.intro k)

theorem apart {a : SetFormula} (h : H.Holds a) (hn : H.Holds (nf a)) : False :=
  H.not_falsum (H.holds_map₂ h hn (fun _ x nx => nx x))

theorem holds_imp (a b : SetFormula) :
    H.Holds (.imp a b) ↔ (H.Holds a → H.Holds b) := by
  constructor
  · exact fun h ha => H.holds_map₂ h ha (fun _ f x => f x)
  · intro h
    rcases H.either a with ha | ha
    · exact H.holds_map (h ha) (fun _ hb _ => hb)
    · exact H.holds_map ha (fun _ na aa => False.elim (na aa))

theorem holds_all (b : SetFormula) :
    H.Holds (.all b) ↔ ∀ i, H.Holds (instF i b) := by
  constructor
  · intro h i
    exact H.holds_map h (fun v hv => (rz_inst E i b v).mpr (hv (v i)))
  · intro h
    obtain ⟨k, hk | ⟨i, hi⟩⟩ := H.witness b
    · exact ⟨k, hk⟩
    · exact False.elim (H.apart (h i) ⟨k, hi⟩)

def nameSetoid : Setoid ℕ where
  r i j := H.Holds (.eq i j)
  iseqv := ⟨fun i => H.holds_valid (.eq i i) (fun _ => rfl),
    fun {i j} h => H.holds_map (a := .eq i j) h (fun _ h => Eq.symm h),
    fun {i j k} h₁ h₂ => H.holds_map₂ (a := .eq i j) (b := .eq j k) h₁ h₂
      (fun _ => Eq.trans)⟩

abbrev Domain := Quotient H.nameSetoid

def named (i : ℕ) : H.Domain := Quotient.mk _ i

theorem named_surj : Function.Surjective H.named := by
  intro x
  induction x using Quotient.inductionOn with
  | h i => exact ⟨i, rfl⟩

theorem holds_mem_congr {i j k l : ℕ} (h₁ : H.Holds (.eq i k)) (h₂ : H.Holds (.eq j l)) :
    H.Holds (.mem i j) ↔ H.Holds (.mem k l) := by
  have hf : H.Holds (.imp (.mem i j) (.mem k l)) :=
    H.holds_map₂ h₁ h₂ (fun v (x : v i = v k) (y : v j = v l) => by
      change E (v i) (v j) → E (v k) (v l)
      rw [x, y]
      exact id)
  have hb : H.Holds (.imp (.mem k l) (.mem i j)) :=
    H.holds_map₂ h₁ h₂ (fun v (x : v i = v k) (y : v j = v l) => by
      change E (v k) (v l) → E (v i) (v j)
      rw [x, y]
      exact id)
  exact ⟨(H.holds_imp _ _).mp hf, (H.holds_imp _ _).mp hb⟩

def rel (x y : H.Domain) : Prop :=
  Quotient.liftOn₂ x y (fun i j => H.Holds (.mem i j))
    (fun _ _ _ _ h₁ h₂ => propext (H.holds_mem_congr h₁ h₂))

theorem truth (a : SetFormula) (r : ℕ → ℕ) :
    Realize H.rel a (fun i => H.named (r i)) ↔ H.Holds (rn r a) := by
  induction a generalizing r with
  | mem i j => rfl
  | eq i j =>
    exact ⟨fun h => @Quotient.exact ℕ H.nameSetoid _ _ h,
      fun h => @Quotient.sound ℕ H.nameSetoid _ _ h⟩
  | falsum => exact ⟨False.elim, H.not_falsum⟩
  | imp a b ha hb =>
    simp only [Realize, ha, hb, rn, H.holds_imp]
  | all b ih =>
    change (∀ x, Realize H.rel b (scons x (fun i => H.named (r i)))) ↔
      H.Holds (.all (rn (up r) b))
    rw [H.holds_all]
    have h (i : ℕ) : Realize H.rel b (scons (H.named i) (fun j => H.named (r j))) ↔
        H.Holds (instF i (rn (up r) b)) := by
      have h₁ : (fun j => H.named (scons i r j)) =
          scons (H.named i) (fun j => H.named (r j)) := by
        funext j
        cases j <;> rfl
      rw [← h₁, ih]
      apply H.holds_iff
      intro v
      rw [rz_rn, rz_inst, rz_rn]
      have h₂ : (fun j => v (scons i r j)) =
          (fun j => scons (v i) v (up r j)) := by
        funext j
        cases j <;> rfl
      rw [h₂]
    constructor
    · exact fun hh i => (h i).mp (hh (H.named i))
    · intro hh x
      obtain ⟨i, rfl⟩ := H.named_surj x
      exact (h i).mpr (hh i)

theorem transfer (a : SetFormula) (ha : ∀ v, Realize E a v) (u : ℕ → H.Domain) :
    Realize H.rel a u := by
  classical
  choose r hr using fun i => H.named_surj (u i)
  rw [← funext hr, H.truth]
  exact H.holds_valid _ (fun v => (rz_rn E a r v).mpr (ha _))

theorem omitted (x : H.Domain) :
    ∃ b, b.FreeVarsLt 1 ∧ ∃ n, IsNumeral H.rel b.code n ∧
      ¬ (Row H.rel x n ↔ Realize H.rel b (fun _ => n)) := by
  obtain ⟨i, rfl⟩ := H.named_surj x
  obtain ⟨b, hb, k, hk⟩ := H.bad i
  have hf : H.Holds (rn id (badF i b)) :=
    H.holds_map ⟨k, hk⟩ (fun v h => (rz_rn E _ id v).mpr h)
  have hr := (H.truth (badF i b) id).mpr hf
  exact ⟨b, hb, (rz_bad H.rel _ _ _).mp hr⟩

end Run

def extF : SetFormula :=
  .all (.all (.imp (.all (bf (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

def foundationF : SetFormula :=
  .all (.imp (ef (.mem 0 1))
    (ef (cf (.mem 0 1) (.all (.imp (.mem 0 1) (nf (.mem 0 2)))))))

def pairingF : SetFormula :=
  .all (.all (ef (cf (.mem 2 0) (.mem 1 0))))

def unionF : SetFormula :=
  .all (ef (.all (.all (.imp (.mem 0 1) (.imp (.mem 1 3) (.mem 0 2))))))

def subsetF (x y : ℕ) : SetFormula :=
  .all (.imp (.mem 0 (x + 1)) (.mem 0 (y + 1)))

def powerF : SetFormula :=
  .all (ef (.all (.imp (subsetF 0 2) (.mem 0 1))))

def infinityF : SetFormula :=
  ef (cf (ef (cf (.all (nf (.mem 0 1))) (.mem 0 1)))
    (.all (.imp (.mem 0 1) (ef (cf
      (.all (bf (.mem 0 1) (df (.mem 0 2) (.eq 0 2)))) (.mem 0 2))))))

def choiceF : SetFormula :=
  .all (.imp
    (cf (.all (.imp (.mem 0 1) (ef (.mem 0 1))))
      (.all (.all (.imp (.mem 1 2) (.imp (.mem 0 2) (.imp (nf (.eq 1 0))
        (.all (.imp (.mem 0 2) (nf (.mem 0 1))))))))))
    (ef (.all (.imp (.mem 0 2) (ef (cf (cf (.mem 0 1) (.mem 0 2))
      (.all (.imp (cf (.mem 0 2) (.mem 0 3)) (.eq 0 1)))))))))

def coreF : SetFormula :=
  cf extF (cf foundationF (cf pairingF (cf unionF (cf powerF (cf infinityF choiceF)))))

def CoreZFC : Prop :=
  AxExtensionality E ∧ AxFoundation E ∧ AxPairing E ∧ AxUnion E ∧ AxPower E ∧
    AxInfinity E ∧ AxChoice E

theorem rz_core (v : ℕ → M) : Realize E coreF v ↔ CoreZFC E := by
  simp only [coreF, extF, foundationF, pairingF, unionF, powerF, subsetF, infinityF, choiceF,
    CoreZFC, AxExtensionality, AxFoundation, AxPairing, AxUnion, AxPower, AxInfinity,
    IsInductive, AxChoice, ExistsUnique, Realize, rz_nf, rz_ef, rz_cf, rz_bf, rz_df, sc0, scs, and_imp]

theorem sc_comp (v : ℕ → M) (i : ℕ) (r : ℕ → ℕ) :
    (fun j => v (scons i r j)) = scons (v i) (fun j => v (r j)) := by
  funext j
  cases j <;> rfl

def separationF (a : SetFormula) : SetFormula :=
  .all (ef (.all (bf (.mem 0 1) (cf (.mem 0 2) (rn (scons 0 (fun i => i + 3)) a)))))

def replacementF (a : SetFormula) : SetFormula :=
  .all (.imp
    (.all (.imp (.mem 0 1) (ef (cf
      (rn (scons 0 (scons 1 (fun i => i + 3))) a)
      (.all (.imp (rn (scons 0 (scons 2 (fun i => i + 4))) a) (.eq 0 1)))))))
    (ef (.all (.imp (.mem 0 2) (ef (cf
      (.mem 0 2) (rn (scons 0 (scons 1 (fun i => i + 4))) a)))))))

theorem rz_separation (a : SetFormula) (v : ℕ → M) :
    Realize E (separationF a) v ↔
      ∀ p : M, ∃ b, ∀ x, E x b ↔ E x p ∧ Realize E a (scons x v) := by
  simp only [separationF, Realize, rz_ef, rz_bf, rz_cf, rz_rn, sc_comp, sc0, scs]

theorem rz_replacement (a : SetFormula) (v : ℕ → M) :
    Realize E (replacementF a) v ↔ ∀ p : M,
      (∀ x, E x p → ∃! y, Realize E a (scons y (scons x v))) →
        ∃ b, ∀ x, E x p → ∃ y, E y b ∧ Realize E a (scons y (scons x v)) := by
  simp only [replacementF, Realize, rz_ef, rz_cf, rz_rn, sc_comp, sc0, scs, ExistsUnique]

theorem transfer_zfc {N : Type} (R : N → N → Prop) (x : N)
    (t : ∀ a : SetFormula, (∀ v, Realize E a v) → ∀ u, Realize R a u)
    (h : IsZFCModel E) : IsZFCModel R := by
  obtain ⟨he, hf, hp, hu, hw, hi, hs, hr, hc⟩ := h
  have hcore : CoreZFC E := ⟨he, hf, hp, hu, hw, hi, hc⟩
  have hc' : CoreZFC R := (rz_core R (fun _ => x)).mp
    (t coreF (fun v => (rz_core E v).mpr hcore) _)
  obtain ⟨he', hf', hp', hu', hw', hi', hc'⟩ := hc'
  refine ⟨he', hf', hp', hu', hw', hi', ?_, ?_, hc'⟩
  · intro a v
    exact (rz_separation R a v).mp
      (t (separationF a) (fun w => (rz_separation E a w).mpr (hs a w)) v)
  · intro a v
    exact (rz_replacement R a v).mp
      (t (replacementF a) (fun w => (rz_replacement E a w).mpr (hr a w)) v)

theorem numeral_subset (he : AxExtensionality E) {w n : M} (hw : IsInductive E w)
    {k : ℕ} (hn : IsNumeral E k n) : E n w ∧ ∀ z, E z n → E z w := by
  induction k generalizing n with
  | zero =>
    obtain ⟨e, he', hew⟩ := hw.1
    have hne : n = e := he n e (fun z => ⟨fun h => (hn z h).elim, fun h => (he' z h).elim⟩)
    exact ⟨hne ▸ hew, fun z hz => (hn z hz).elim⟩
  | succ k ih =>
    obtain ⟨m, hm, hn⟩ := hn
    obtain ⟨hmw, hsub⟩ := ih hm
    obtain ⟨s, hs, hsw⟩ := hw.2 m hmw
    have hns : n = s := he n s (fun z => (hn z).trans (hs z).symm)
    refine ⟨hns ▸ hsw, fun z hz => ?_⟩
    rcases (hn z).mp hz with hz | rfl
    · exact hsub z hz
    · exact hmw

theorem omega_of_pairset (hi : AxInfinity E) (hf : HasPairSet E) : ∃ w, IsOmega E w := by
  obtain ⟨w, hw⟩ := hi
  obtain ⟨e, he, _⟩ := hw.1
  obtain ⟨n, hn, _⟩ := inductive_num E w hw SetFormula.falsum.code
  obtain ⟨f, hdom, hrows⟩ := hf
  have hs : IsRealSetOf E .falsum e :=
    fun r => ⟨fun h => (he r h).elim, fun h => h.2.elim⟩
  obtain ⟨p, hp, _⟩ := (hrows .falsum trivial n hn e).mpr hs
  obtain ⟨w', _, _, hw', _, _⟩ := hdom p hp
  exact ⟨w', hw'⟩

theorem realset_exists (hp : AxPower E) (hs : AxSeparation E) {w : M}
    (hw : IsOmega E w) (a : SetFormula) : ∃ s, IsRealSetOf E a s := by
  obtain ⟨p, hp⟩ := hp w
  obtain ⟨s, hs⟩ := hs (cf (subsetF 0 1) (rn (fun _ => 0) a)) (fun _ => w) p
  refine ⟨s, fun r => ?_⟩
  have h := hs r
  simp only [rz_cf, subsetF, Realize, sc0, scs, rz_rn] at h
  constructor
  · intro hr
    obtain ⟨_, hsub, ha⟩ := h.mp hr
    exact ⟨⟨w, hw, hsub⟩, ha⟩
  · rintro ⟨⟨w', hw', hsub⟩, ha⟩
    have hsub' : ∀ z, E z r → E z w := fun z hz => hw'.2 w hw.1 z (hsub z hz)
    exact h.mpr ⟨hp r hsub', hsub', ha⟩

theorem pairset_row (E : M → M → Prop)
    {f n : M} {a : SetFormula} (ha : a.FreeVarsLt 1) (hn : IsNumeral E a.code n)
    (hrows : ∀ σ : SetFormula, σ.FreeVarsLt 1 → ∀ k : M, IsNumeral E σ.code k →
      ∀ y : M, (∃ p, E p f ∧ IsKPair E k y p) ↔ IsRealSetOf E σ y)
    (hnr : IsReal E n) (hs : ∃ s, IsRealSetOf E a s) :
    Row E f n ↔ Realize E a (fun _ => n) := by
  constructor
  · rintro ⟨s, p, hp, hk, hns⟩
    exact (((hrows a ha n hn s).mp ⟨p, hp, hk⟩ n).mp hns).2
  · intro ht
    obtain ⟨s, hs⟩ := hs
    obtain ⟨p, hp, hk⟩ := (hrows a ha n hn s).mpr hs
    exact ⟨s, p, hp, hk, (hs n).mpr ⟨hnr, ht⟩⟩

end OMA_Helpers

open OMA.S_mo_103917 OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_103917.main := by
  intro h hall
  obtain ⟨M, E, hE⟩ := h
  let H := makeRun E hE.2.2.2.2.2.1
  have hR : IsZFCModel H.rel := transfer_zfc E H.rel (H.named 0) H.transfer hE
  have hf := hall H.Domain H.rel hR
  obtain ⟨he, _, _, _, hp, hi, hs, _, _⟩ := hR
  obtain ⟨w, hw⟩ := omega_of_pairset H.rel hi hf
  obtain ⟨f, _, hrows⟩ := hf
  obtain ⟨a, ha, n, hn, hb⟩ := H.omitted f
  have hnr : IsReal H.rel n := ⟨w, hw, (numeral_subset H.rel he hw.1 hn).2⟩
  exact hb (pairset_row H.rel ha hn hrows hnr (realset_exists H.rel hp hs hw a))
