import OMAStatements.S_mo_143455

open OMA.S_mo_143455

namespace OMA.P_mo_143455

def evenPart (x : Baire) : Baire := fun i => x (2 * i)
def oddPart (x : Baire) : Baire := fun i => x (2 * i + 1)
def join (x y : Baire) : Baire := fun i => if i % 2 = 0 then x (i / 2) else y (i / 2)

lemma even_join (x y : Baire) : evenPart (join x y) = x := by
  funext i
  have hd : 2 * i / 2 = i := by omega
  simp [evenPart, join, hd]

lemma odd_join (x y : Baire) : oddPart (join x y) = y := by
  funext i
  have hd : (2 * i + 1) / 2 = i := by omega
  simp [oddPart, join, hd]

lemma measurable_even : Measurable evenPart :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_odd : Measurable oddPart :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma sigma_congr {n : ℕ} {X : Type} [MeasurableSpace X] {p q : X → Prop}
    (h : ∀ x, p x ↔ q x) (hp : SigmaLevel n p) : SigmaLevel n q :=
  (funext fun x => propext (h x)) ▸ hp

lemma pi_congr {n : ℕ} {X : Type} [MeasurableSpace X] {p q : X → Prop}
    (h : ∀ x, p x ↔ q x) (hp : PiLevel n p) : PiLevel n q :=
  (funext fun x => propext (h x)) ▸ hp

lemma sigma_preimage (n : ℕ) {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {p : Y → Prop} {f : X → Y} (hf : Measurable f) (hp : SigmaLevel n p) :
    SigmaLevel n (fun x => p (f x)) := by
  induction n generalizing X Y with
  | zero =>
      exact (show MeasurableSet {y | p y} from hp).preimage hf
  | succ n ih =>
      obtain ⟨q, hq, hp⟩ := hp
      refine ⟨fun z => q (f z.1, z.2), ?_, fun x => hp (f x)⟩
      exact ih ((hf.comp measurable_fst).prodMk measurable_snd) hq

lemma pi_preimage (n : ℕ) {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {p : Y → Prop} {f : X → Y} (hf : Measurable f) (hp : PiLevel n p) :
    PiLevel n (fun x => p (f x)) :=
  sigma_preimage n (p := fun y => ¬ p y) (f := f) hf hp

lemma sigma_pi_succ {n : ℕ} {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : SigmaLevel n p) : PiLevel (n + 1) p := by
  refine ⟨fun z => p z.1, sigma_preimage n measurable_fst hp, ?_⟩
  intro x
  exact ⟨fun h => ⟨fun _ => 0, h⟩, fun ⟨_, h⟩ => h⟩

lemma pi_sigma_succ {n : ℕ} {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : PiLevel n p) : SigmaLevel (n + 1) p := by
  classical
  refine ⟨fun z => ¬ p z.1, sigma_preimage n (p := fun x => ¬ p x) measurable_fst hp, ?_⟩
  intro x
  exact ⟨fun h => ⟨fun _ => 0, fun hn => hn h⟩, fun ⟨_, h⟩ => not_not.mp h⟩

lemma sigma_succ (n : ℕ) {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : SigmaLevel n p) : SigmaLevel (n + 1) p := by
  induction n generalizing X with
  | zero => exact pi_sigma_succ (show PiLevel 0 p from
      (show MeasurableSet {x | p x} from hp).compl)
  | succ n ih =>
      obtain ⟨q, hq, hp⟩ := hp
      exact ⟨q, ih hq, hp⟩

lemma sigma_borel (n : ℕ) {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : MeasurableSet {x | p x}) : SigmaLevel n p := by
  induction n with
  | zero => exact hp
  | succ n ih => exact sigma_succ n ih

lemma pi_borel (n : ℕ) {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : MeasurableSet {x | p x}) : PiLevel n p :=
  sigma_borel n hp.compl

lemma sigma_bool (n : ℕ) {X : Type} [MeasurableSpace X] (p q : X → Prop)
    (hp : SigmaLevel n p) (hq : SigmaLevel n q) :
    SigmaLevel n (fun x => p x ∧ q x) ∧ SigmaLevel n (fun x => p x ∨ q x) := by
  classical
  induction n generalizing X with
  | zero =>
      change MeasurableSet {x | p x} at hp
      change MeasurableSet {x | q x} at hq
      exact ⟨hp.inter hq, hp.union hq⟩
  | succ n ih =>
      obtain ⟨u, hu, hpu⟩ := hp
      obtain ⟨v, hv, hqv⟩ := hq
      let l : X × Baire → X × Baire := fun z => (z.1, evenPart z.2)
      let r : X × Baire → X × Baire := fun z => (z.1, oddPart z.2)
      have hl : Measurable l := measurable_fst.prodMk (measurable_even.comp measurable_snd)
      have hr : Measurable r := measurable_fst.prodMk (measurable_odd.comp measurable_snd)
      obtain ⟨hi, ho⟩ := ih _ _ (sigma_preimage n hl hu) (sigma_preimage n hr hv)
      constructor
      · refine ⟨fun z => u (l z) ∨ v (r z), ho, ?_⟩
        intro x
        dsimp only
        rw [hpu, hqv]
        constructor
        · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          exact ⟨join a b, by simpa [l, r, even_join, odd_join] using And.intro ha hb⟩
        · rintro ⟨w, hw⟩
          exact ⟨⟨evenPart w, fun h => hw (Or.inl h)⟩,
            ⟨oddPart w, fun h => hw (Or.inr h)⟩⟩
      · refine ⟨fun z => u (l z) ∧ v (r z), hi, ?_⟩
        intro x
        dsimp only
        rw [hpu, hqv]
        constructor
        · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
          · exact ⟨join a (fun _ => 0), fun h => ha (by simpa [l, even_join] using h.1)⟩
          · exact ⟨join (fun _ => 0) b, fun h => hb (by simpa [r, odd_join] using h.2)⟩
        · rintro ⟨w, hw⟩
          by_cases h : u (x, evenPart w)
          · exact Or.inr ⟨oddPart w, fun hv => hw ⟨h, hv⟩⟩
          · exact Or.inl ⟨evenPart w, h⟩

lemma sigma_and {n : ℕ} {X : Type} [MeasurableSpace X] {p q : X → Prop}
    (hp : SigmaLevel n p) (hq : SigmaLevel n q) : SigmaLevel n (fun x => p x ∧ q x) :=
  (sigma_bool n p q hp hq).1

lemma sigma_or {n : ℕ} {X : Type} [MeasurableSpace X] {p q : X → Prop}
    (hp : SigmaLevel n p) (hq : SigmaLevel n q) : SigmaLevel n (fun x => p x ∨ q x) :=
  (sigma_bool n p q hp hq).2

lemma pi_and {n : ℕ} {X : Type} [MeasurableSpace X] {p q : X → Prop}
    (hp : PiLevel n p) (hq : PiLevel n q) : PiLevel n (fun x => p x ∧ q x) := by
  classical
  exact sigma_congr (fun _ => not_and_or.symm) (sigma_or hp hq)

lemma pi_or {n : ℕ} {X : Type} [MeasurableSpace X] {p q : X → Prop}
    (hp : PiLevel n p) (hq : PiLevel n q) : PiLevel n (fun x => p x ∨ q x) :=
  sigma_congr (fun _ => not_or.symm) (sigma_and hp hq)

lemma pi_not {n : ℕ} {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : SigmaLevel n p) : PiLevel n (fun x => ¬ p x) := by
  classical
  exact sigma_congr (fun _ => not_not.symm) hp

lemma delta_not {n : ℕ} {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : DeltaLevel n p) : DeltaLevel n (fun x => ¬ p x) :=
  ⟨hp.2, pi_not hp.1⟩

lemma sigma_exists (n : ℕ) {X : Type} [MeasurableSpace X] {p : X × Baire → Prop}
    (hp : SigmaLevel (n + 1) p) : SigmaLevel (n + 1) (fun x => ∃ y, p (x, y)) := by
  obtain ⟨q, hq, hrel⟩ := hp
  let f : X × Baire → (X × Baire) × Baire := fun z => ((z.1, evenPart z.2), oddPart z.2)
  have hf : Measurable f := (measurable_fst.prodMk (measurable_even.comp measurable_snd)).prodMk
    (measurable_odd.comp measurable_snd)
  refine ⟨fun z => q (f z), sigma_preimage n hf hq, ?_⟩
  intro x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := (hrel (x, y)).mp hy
    exact ⟨join y z, by simpa [f, even_join, odd_join] using hz⟩
  · rintro ⟨w, hw⟩
    exact ⟨evenPart w, (hrel _).mpr ⟨oddPart w, hw⟩⟩

lemma pi_forall (n : ℕ) {X : Type} [MeasurableSpace X] {p : X × Baire → Prop}
    (hp : PiLevel (n + 1) p) : PiLevel (n + 1) (fun x => ∀ y, p (x, y)) := by
  classical
  exact sigma_congr (fun _ => not_forall.symm) (sigma_exists n hp)

lemma sigma_project {n : ℕ} {X : Type} [MeasurableSpace X] {p : X × Baire → Prop}
    (hp : PiLevel n p) : SigmaLevel (n + 1) (fun x => ∃ y, p (x, y)) := by
  classical
  refine ⟨fun z => ¬ p z, hp, ?_⟩
  intro x
  simp only [not_not]

def tail (c : Baire) : Baire := fun i => c (i + 1)
def boundCode (c : Baire) : Baire := evenPart (tail c)
def mapCode (c : Baire) : Baire := oddPart (tail c)

def makeCode (t f : Baire) : Baire
  | 0 => 0
  | i + 1 => join t f i

lemma measurable_tail : Measurable tail :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_boundCode : Measurable boundCode := measurable_even.comp measurable_tail
lemma measurable_mapCode : Measurable mapCode := measurable_odd.comp measurable_tail

def active {n : ℕ} (N : CompleteNorm n) (c : Baire) : Prop := c 0 = 0 ∧ N.U (boundCode c)

lemma active_make {n : ℕ} {N : CompleteNorm n} {t f : Baire} (ht : N.U t) :
    active N (makeCode t f) := by
  change 0 = 0 ∧ N.U (evenPart (join t f))
  rw [even_join]
  exact ⟨rfl, ht⟩

lemma active_pi {n : ℕ} (N : CompleteNorm n) : PiLevel n (active N) :=
  pi_and (pi_borel n (measurable_pi_apply (X := fun _ : ℕ => ℕ) 0 (measurableSet_singleton 0)))
    (pi_preimage n measurable_boundCode N.coanalytic)

def cutInput (C : ContinuousCodes) (z : Baire × Baire) : Baire × Baire :=
  (C.eval (mapCode z.1, z.2), boundCode z.1)

lemma measurable_cutInput (C : ContinuousCodes) : Measurable (cutInput C) :=
  (C.measurable_eval.comp ((measurable_mapCode.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_boundCode.comp measurable_fst)

def represented {n : ℕ} (N : CompleteNorm n) (C : ContinuousCodes) (c x : Baire) : Prop :=
  N.belowPi (cutInput C (c, x))

def signed {n : ℕ} (N : CompleteNorm n) (C : ContinuousCodes) (flip : Bool)
    (z : Baire × Baire) : Prop :=
  if flip then ¬ N.belowSigma (cutInput C z) else N.belowPi (cutInput C z)

lemma signed_pi {n : ℕ} (N : CompleteNorm n) (C : ContinuousCodes) (flip : Bool) :
    PiLevel n (signed N C flip) := by
  cases flip
  · exact pi_preimage n (p := N.belowPi) (measurable_cutInput C) N.pi_class
  · exact pi_preimage n (p := fun z => ¬ N.belowSigma z) (measurable_cutInput C)
      (pi_not N.sigma_class)

lemma cut_agree {n : ℕ} {N : CompleteNorm n} (C : ContinuousCodes) {c : Baire}
    (hc : active N c) (x : Baire) :
    N.belowSigma (cutInput C (c, x)) ↔ represented N C c x := by
  exact (N.sigma_spec _ hc.2 _).trans (N.pi_spec _ hc.2 _).symm

lemma represented_delta {n : ℕ} {N : CompleteNorm n} (C : ContinuousCodes) {c : Baire}
    (hc : active N c) : DeltaLevel n (represented N C c) := by
  refine ⟨sigma_congr (cut_agree C hc) ?_, ?_⟩
  · exact sigma_preimage n ((measurable_cutInput C).comp measurable_prodMk_left) N.sigma_class
  · exact pi_preimage n (p := N.belowPi)
      ((measurable_cutInput C).comp measurable_prodMk_left) N.pi_class

lemma represented_onto {n : ℕ} (N : CompleteNorm (n + 1)) (C : ContinuousCodes) :
    ∀ A : {A : Baire → Prop // DeltaLevel (n + 1) A},
      ∃ c, ∃ hc : active N c, (⟨represented N C c, represented_delta C hc⟩ :
        {A : Baire → Prop // DeltaLevel (n + 1) A}) = A := by
  intro ⟨A, hA⟩
  obtain ⟨f, hf⟩ := N.complete A hA.2
  let B : Baire → Prop := fun y => ∃ x, A x ∧ f x = y
  have hfm : Measurable f := f.continuous.measurable
  have graph : MeasurableSet {p : Baire × Baire | f p.2 = p.1} :=
    measurableSet_eq_fun (hfm.comp measurable_snd) measurable_fst
  have hB : SigmaLevel (n + 1) B :=
    sigma_exists n (sigma_and (sigma_preimage (n + 1) measurable_snd hA.1)
      (sigma_borel (n + 1) graph))
  obtain ⟨t, ht, htbound⟩ := N.bounded B hB (by
    rintro y ⟨x, hx, rfl⟩
    exact (hf x).mp hx)
  obtain ⟨k, hk⟩ := C.codes f
  refine ⟨makeCode t k, active_make ht, Subtype.ext ?_⟩
  funext x
  apply propext
  change N.belowPi (C.eval (oddPart (join t k), x), evenPart (join t k)) ↔ A x
  rw [even_join, odd_join, hk, N.pi_spec t ht, ← hf]
  exact ⟨And.left, fun hx => ⟨hx, htbound _ ⟨x, hx, rfl⟩⟩⟩

abbrev CodePair := Baire × Baire
abbrev Position := (CodePair × Baire) × Baire

def matrix {n : ℕ} (N : CompleteNorm n) (C : ContinuousCodes) (P : Plays)
    (against flip : Bool) (p : Position) : Prop :=
  let left := (p.1.1.1, P.left (p.1.2, p.2))
  let right := (p.1.1.2, P.right (p.1.2, p.2))
  let a := signed N C false left
  let na := signed N C true left
  let b := signed N C flip right
  let nb := signed N C (!flip) right
  let legal := P.legal (p.1.2, p.2)
  if against then ¬ legal ∨ ((a ∧ nb) ∨ (na ∧ b))
  else legal ∧ ((a ∧ b) ∨ (na ∧ nb))

lemma matrix_pi {n : ℕ} (N : CompleteNorm n) (C : ContinuousCodes) (P : Plays)
    (against flip : Bool) : PiLevel n (matrix N C P against flip) := by
  let play : Position → Baire × Baire := fun p => (p.1.2, p.2)
  have hp : Measurable play := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  let left : Position → Baire × Baire := fun p => (p.1.1.1, P.left (play p))
  let right : Position → Baire × Baire := fun p => (p.1.1.2, P.right (play p))
  have hl : Measurable left :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk (P.measurable_left.comp hp)
  have hr : Measurable right :=
    (measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk (P.measurable_right.comp hp)
  have hlegal : MeasurableSet {p : Position | P.legal (play p)} :=
    P.measurable_legal.preimage hp
  have ha := pi_preimage n hl (signed_pi N C false)
  have hna := pi_preimage n hl (signed_pi N C true)
  have hb := pi_preimage n hr (signed_pi N C flip)
  have hnb := pi_preimage n hr (signed_pi N C (!flip))
  cases against
  · exact pi_and (pi_borel n hlegal) (pi_or (pi_and ha hb) (pi_and hna hnb))
  · exact pi_or (pi_borel n hlegal.compl) (pi_or (pi_and ha hnb) (pi_and hna hb))

lemma matrix_spec {n : ℕ} {N : CompleteNorm n} (C : ContinuousCodes) (P : Plays)
    (against flip : Bool) {c d : Baire} (hc : active N c) (hd : active N d) (s m : Baire) :
    matrix N C P against flip (((c, d), s), m) ↔
      let A := represented N C c
      let B := if flip then fun x => ¬ represented N C d x else represented N C d
      if against then ¬ P.win A B (s, m) else P.win A B (s, m) := by
  classical
  have hleft := cut_agree C hc (P.left (s, m))
  have hright := cut_agree C hd (P.right (s, m))
  unfold represented at hleft hright
  cases against <;> cases flip <;>
    simp [matrix, signed, Plays.win, represented, hleft, hright] <;> tauto

def verdict {n : ℕ} (N : CompleteNorm n) (C : ContinuousCodes) (P : Plays)
    (against flip : Bool) (p : CodePair) : Prop :=
  ∃ s : Baire, ∀ m : Baire, matrix N C P against flip ((p, s), m)

lemma verdict_sigma {k : ℕ} (N : CompleteNorm (k + 1)) (C : ContinuousCodes) (P : Plays)
    (against flip : Bool) : SigmaLevel (k + 2) (verdict N C P against flip) :=
  sigma_project (pi_forall k (matrix_pi N C P against flip))

lemma second_verdict {n : ℕ} {N : CompleteNorm n} (C : ContinuousCodes) (G : WadgeGames n)
    (flip : Bool) {c d : Baire} (hc : active N c) (hd : active N d) :
    verdict N C G.second false flip (c, d) ↔
      WadgeLE (represented N C c)
        (if flip then fun x => ¬ represented N C d x else represented N C d) := by
  have hB : DeltaLevel n
      (if flip then fun x => ¬ represented N C d x else represented N C d) := by
    cases flip
    · exact represented_delta C hd
    · exact delta_not (represented_delta C hd)
  rw [G.second_spec _ _ (represented_delta C hc) hB]
  exact exists_congr fun s => forall_congr' fun m => matrix_spec C _ false flip hc hd s m

lemma first_verdict {n : ℕ} {N : CompleteNorm n} (C : ContinuousCodes) (G : WadgeGames n)
    (flip : Bool) {c d : Baire} (hc : active N c) (hd : active N d) :
    verdict N C G.first true flip (c, d) ↔
      ¬ WadgeLE (represented N C c)
        (if flip then fun x => ¬ represented N C d x else represented N C d) := by
  have hB : DeltaLevel n
      (if flip then fun x => ¬ represented N C d x else represented N C d) := by
    cases flip
    · exact represented_delta C hd
    · exact delta_not (represented_delta C hd)
  rw [G.first_spec _ _ (represented_delta C hc) hB]
  exact exists_congr fun s => forall_congr' fun m => matrix_spec C _ true flip hc hd s m

noncomputable def codeRank {n : ℕ} {α : Ordinal.{0}} (N : CompleteNorm n) (C : ContinuousCodes)
    (W : WadgeRanking n α) (c : Baire) : Ordinal.{0} := by
  classical
  exact if h : active N c then (W.rank ⟨represented N C c, represented_delta C h⟩).val else α

lemma codeRank_active {n : ℕ} {α : Ordinal.{0}} {N : CompleteNorm n} (C : ContinuousCodes)
    (W : WadgeRanking n α) {c : Baire} (h : active N c) :
    codeRank N C W c = (W.rank ⟨represented N C c, represented_delta C h⟩).val := by
  simp [codeRank, h]

lemma codeRank_inactive {n : ℕ} {α : Ordinal.{0}} {N : CompleteNorm n} (C : ContinuousCodes)
    (W : WadgeRanking n α) {c : Baire} (h : ¬ active N c) : codeRank N C W c = α := by
  simp [codeRank, h]

lemma codeRank_le {n : ℕ} {α : Ordinal.{0}} (N : CompleteNorm n) (C : ContinuousCodes)
    (W : WadgeRanking n α) (c : Baire) : codeRank N C W c ≤ α := by
  by_cases h : active N c
  · rw [codeRank_active C W h]
    exact (W.rank _).property.le
  · exact (codeRank_inactive C W h).le

lemma codeRank_compare {n : ℕ} {α : Ordinal.{0}} {N : CompleteNorm n}
    (C : ContinuousCodes) (W : WadgeRanking n α) {c d : Baire}
    (hc : active N c) (hd : active N d) :
    codeRank N C W c ≤ codeRank N C W d ↔
      WadgeLE (represented N C c) (represented N C d) ∨
      WadgeLE (represented N C c) (fun x => ¬ represented N C d x) := by
  rw [codeRank_active C W hc, codeRank_active C W hd]
  exact W.compare ⟨_, represented_delta C hc⟩ ⟨_, represented_delta C hd⟩

lemma codeRank_delta {k : ℕ} {α : Ordinal.{0}} (N : CompleteNorm (k + 1))
    (C : ContinuousCodes) (G : WadgeGames (k + 1)) (W : WadgeRanking (k + 1) α) :
    DeltaLevel (k + 2) (fun p : CodePair => codeRank N C W p.1 ≤ codeRank N C W p.2) := by
  classical
  have hA : SigmaLevel (k + 2) (active N) := pi_sigma_succ (active_pi N)
  have hNA : SigmaLevel (k + 2) (fun c => ¬ active N c) := sigma_succ (k + 1) (active_pi N)
  have hleft := sigma_preimage (k + 2) (X := CodePair) measurable_fst hA
  have hright := sigma_preimage (k + 2) (X := CodePair) measurable_snd hA
  have hnleft := sigma_preimage (k + 2) (X := CodePair) measurable_fst hNA
  have hnright := sigma_preimage (k + 2) (X := CodePair) measurable_snd hNA
  refine ⟨sigma_congr ?_ (sigma_or hnright (sigma_and hleft
      (sigma_or (verdict_sigma N C G.second false false) (verdict_sigma N C G.second false true)))),
    sigma_congr ?_ (sigma_and hright (sigma_or hnleft
      (sigma_and (verdict_sigma N C G.first true false) (verdict_sigma N C G.first true true))))⟩
  · rintro ⟨c, d⟩
    by_cases hd : active N d
    · by_cases hc : active N c
      · simp only [hc, hd, not_true_eq_false, false_or, true_and,
          second_verdict C G false hc hd, second_verdict C G true hc hd,
          Bool.false_eq_true, if_false, if_true]
        exact (codeRank_compare C W hc hd).symm
      · simp only [hc, hd, not_true_eq_false, false_or, false_and, false_iff]
        rw [codeRank_inactive C W hc, codeRank_active C W hd]
        exact not_le.mpr (W.rank _).property
    · simp only [hd, not_false_eq_true, true_or, true_iff, codeRank_inactive C W hd]
      exact codeRank_le N C W c
  · rintro ⟨c, d⟩
    by_cases hd : active N d
    · by_cases hc : active N c
      · simp only [hc, hd, not_true_eq_false, false_or, true_and,
          first_verdict C G false hc hd, first_verdict C G true hc hd,
          Bool.false_eq_true, if_false, if_true, codeRank_compare C W hc hd, not_or]
      · simp only [hc, hd, not_false_eq_true, true_or, true_and, true_iff]
        rw [codeRank_inactive C W hc, codeRank_active C W hd]
        exact not_le.mpr (W.rank _).property
    · simp only [hd, false_and, false_iff, not_not, codeRank_inactive C W hd]
      exact codeRank_le N C W c

lemma lengths_bounded (n : ℕ) :
    BddAbove {α : Ordinal.{0} | ∃ r : Baire → Set.Iio α, Function.Surjective r ∧
      DeltaLevel n (fun p : CodePair => r p.1 ≤ r p.2)} := by
  refine ⟨(Order.succ (Cardinal.mk Baire)).ord, ?_⟩
  rintro α ⟨r, hr, _⟩
  have hcard := Cardinal.lift_mk_le_lift_mk_of_surjective hr
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lift, Cardinal.lift_le] at hcard
  exact (Cardinal.lt_ord.mpr (Order.lt_succ_iff.mpr hcard)).le

lemma strict_bound {k : ℕ} {α : Ordinal.{0}} (N : CompleteNorm (k + 1)) (C : ContinuousCodes)
    (G : WadgeGames (k + 1)) (W : WadgeRanking (k + 1) α) :
    α < projectiveOrdinal (k + 2) := by
  classical
  let r : Baire → Set.Iio (Order.succ α) := fun c =>
    ⟨codeRank N C W c, Order.lt_succ_iff.mpr (codeRank_le N C W c)⟩
  have hr : Function.Surjective r := by
    intro ⟨β, hβ⟩
    change β < Order.succ α at hβ
    obtain h | h := lt_or_eq_of_le (Order.lt_succ_iff.mp hβ)
    · obtain ⟨A, hA⟩ := W.onto ⟨β, h⟩
      obtain ⟨c, hc, eq⟩ := represented_onto N C A
      refine ⟨c, Subtype.ext ?_⟩
      change codeRank N C W c = β
      rw [codeRank_active C W hc, eq, hA]
    · have hc : ¬ active N (fun _ => 1) := by
        simp [active]
      refine ⟨fun _ => 1, Subtype.ext ?_⟩
      change codeRank N C W (fun _ => 1) = β
      rw [codeRank_inactive C W hc, h]
  exact (Order.lt_succ α).trans_le
    (le_csSup (lengths_bounded (k + 2)) ⟨r, hr, codeRank_delta N C G W⟩)

end OMA.P_mo_143455

theorem OMA.solution : type_of% @OMA.S_mo_143455.main := by
  intro n odd α N C G W
  cases n with
  | zero => exact (Nat.not_odd_zero odd).elim
  | succ k => exact OMA.P_mo_143455.strict_bound N C G W
