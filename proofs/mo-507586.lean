import OMAStatements.S_mo_507586
import Mathlib

namespace OMA_H_S
open OMA.S_mo_507586 ZFSet
universe u

lemma L0 : L (0 : Ordinal.{u}) = ∅ := by
  unfold L; exact Ordinal.limitRecOn_zero ..
lemma LS (a : Ordinal.{u}) : L (a+1) = Def (L a) := by
  unfold L; exact Ordinal.limitRecOn_add_one ..
lemma memL {a : Ordinal.{u}} (h : Order.IsSuccLimit a) (x : ZFSet.{u}) : x ∈ L a ↔ ∃ b < a, x ∈ L b := by
  have e : L a = ZFSet.sUnion (ZFSet.range fun β : Set.Iio a => L β.1) := by
    unfold L; exact Ordinal.limitRecOn_limit _ _ _ _ h
  rw [e, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨z, hz, hx⟩
    rw [ZFSet.mem_range] at hz
    obtain ⟨⟨b, hb⟩, rfl⟩ := hz
    exact ⟨b, hb, hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨L b, ZFSet.mem_range.2 ⟨⟨b, hb⟩, rfl⟩, hx⟩

lemma memDef (M s : ZFSet.{u}) : s ∈ Def M ↔ s ⊆ M ∧ IsDefinableOver M s := by
  unfold Def; rw [ZFSet.mem_sep, ZFSet.mem_powerset]

lemma defsep (M : ZFSet.{u}) (k : ℕ) (φ : SetFormula (k+1)) (p : Fin k → ZFSet.{u}) (hp : ∀ i, p i ∈ M) :
    ZFSet.sep (fun x => sat M φ (Fin.cons x p)) M ∈ Def M := by
  rw [memDef]
  exact ⟨fun z hz => (ZFSet.mem_sep.1 hz).1, k, φ, p, hp, rfl⟩

lemma subDef {M : ZFSet.{u}} (hM : M.IsTransitive) : M ⊆ Def M := by
  intro a ha
  have := defsep M 1 (.mem 0 1) (fun _ => a) (fun _ => ha)
  have e : ZFSet.sep (fun x => sat M (.mem 0 1) (Fin.cons x (fun _ : Fin 1 => a))) M = a := by
    ext z
    rw [ZFSet.mem_sep]
    change z ∈ M ∧ z ∈ a ↔ z ∈ a
    exact ⟨And.right, fun h => ⟨hM.mem_trans h ha, h⟩⟩
  rwa [e] at this

lemma trans (a : Ordinal.{u}) : (L a).IsTransitive := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [L0]; intro y hy; simp at hy
  | add_one a ih =>
    rw [LS]; intro y hy z hz
    exact subDef ih (((memDef _ _).1 hy).1 hz)
  | limit a h ih =>
    intro y hy z hz
    obtain ⟨b, hb, hy⟩ := (memL h _).1 hy
    exact (memL h _).2 ⟨b, hb, (ih b hb).mem_trans hz hy⟩

lemma mono {b a : Ordinal.{u}} (hba : b ≤ a) : L b ⊆ L a := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.1 hba]
  | add_one a ih =>
    rcases hba.lt_or_eq with h | h
    · intro x hx
      rw [LS]
      exact subDef (trans a) (ih (Order.lt_add_one_iff.1 h) hx)
    · rw [h]
  | limit a h ih =>
    rcases hba.lt_or_eq with h' | h'
    · intro x hx; exact (memL h _).2 ⟨b, h', hx⟩
    · rw [h']

def tr {n} (i : Fin n) : SetFormula n :=
  .neg (.ex (.conj (.mem 0 i.succ) (.ex (.conj (.mem 0 (Fin.succ 0)) (.neg (.mem 0 i.succ.succ))))))

lemma sat_tr {n} (M : ZFSet.{u}) (hM : M.IsTransitive) (i : Fin n) (env : Fin n → ZFSet.{u}) (h : env i ∈ M) :
    sat M (tr i) env ↔ (env i).IsTransitive := by
  simp only [tr, sat, Fin.cons_zero, Fin.cons_succ]
  constructor
  · intro H y hy z hz
    by_contra hc
    have hyM := hM.mem_trans hy h
    exact H ⟨y, hyM, hy, z, hM.mem_trans hz hyM, hz, hc⟩
  · rintro H ⟨y, _, hy, z, _, hz, hc⟩
    exact hc (H.mem_trans hz hy)

def ordf : SetFormula 1 :=
  .conj (tr 0) (.neg (.ex (.conj (.mem 0 (Fin.succ 0)) (.neg (tr 0)))))

lemma sat_ord (M : ZFSet.{u}) (hM : M.IsTransitive) (x : ZFSet.{u}) (hx : x ∈ M) (p : Fin 0 → ZFSet.{u}) :
    sat M ordf (Fin.cons x p) ↔ x.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  change sat M (tr 0) (Fin.cons x p) ∧ ¬ (∃ y ∈ M, y ∈ x ∧ ¬ sat M (tr 0) (Fin.cons y (Fin.cons x p))) ↔ _
  rw [sat_tr M hM 0 (Fin.cons x p) hx]
  apply and_congr Iff.rfl
  constructor
  · intro H y hy
    by_contra hc
    have hyM := hM.mem_trans hy hx
    exact H ⟨y, hyM, hy, fun h => hc ((sat_tr M hM 0 (Fin.cons y (Fin.cons x p)) hyM).1 h)⟩
  · rintro H ⟨y, hyM, hy, hc⟩
    exact hc ((sat_tr M hM 0 (Fin.cons y (Fin.cons x p)) hyM).2 (H y hy))

lemma ords (a : Ordinal.{u}) : (∀ x ∈ L a, x.IsOrdinal → x ∈ a.toZFSet) ∧ (∀ b < a, b.toZFSet ∈ L a) := by
  induction a using Ordinal.limitRecOn with
  | zero => exact ⟨fun x hx => by rw [L0] at hx; simp at hx, fun b hb => (not_lt_zero hb).elim⟩
  | add_one a ih =>
    have key : a.toZFSet ∈ L (a+1) := by
      have := defsep (L a) 0 ordf Fin.elim0 (fun i => i.elim0)
      have e : ZFSet.sep (fun x => sat (L a) ordf (Fin.cons x Fin.elim0)) (L a) = a.toZFSet := by
        ext z
        rw [ZFSet.mem_sep]
        constructor
        · rintro ⟨hz, h⟩
          exact ih.1 z hz ((sat_ord _ (trans a) z hz _).1 h)
        · intro h
          obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.1 h
          have := ih.2 c hc
          exact ⟨this, (sat_ord _ (trans a) _ this _).2 (ZFSet.isOrdinal_toZFSet c)⟩
      rwa [e, ← LS] at this
    constructor
    · intro x hx ho
      rw [LS, memDef] at hx
      have hs : x ⊆ a.toZFSet := fun y hy => ih.1 y (hx.1 hy) (ho.mem hy)
      have e := ho.toZFSet_rank_eq
      rw [← e] at hs ⊢
      rw [Ordinal.toZFSet_subset_toZFSet_iff] at hs
      exact Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_add_one_iff.2 hs)
    · intro b hb
      rcases (Order.lt_add_one_iff.1 hb).lt_or_eq with h | h
      · exact mono le_self_add (ih.2 b h)
      · rw [h]; exact key
  | limit a h ih =>
    constructor
    · intro x hx ho
      obtain ⟨b, hb, hx⟩ := (memL h _).1 hx
      exact Ordinal.toZFSet_subset_toZFSet_iff.2 hb.le ((ih b hb).1 x hx ho)
    · intro b hb
      have h1 : b+1 < a := h.add_one_lt hb
      exact (memL h _).2 ⟨b+1, h1, (ih _ h1).2 b (Order.lt_add_one_iff.2 le_rfl)⟩

def ren : ∀ {n m : ℕ}, SetFormula n → (Fin n → Fin m) → SetFormula m
  | _, _, .eq i j, f => .eq (f i) (f j)
  | _, _, .mem i j, f => .mem (f i) (f j)
  | _, _, .neg φ, f => .neg (ren φ f)
  | _, _, .conj φ ψ, f => .conj (ren φ f) (ren ψ f)
  | _, _, .ex φ, f => .ex (ren φ (Fin.cons 0 (Fin.succ ∘ f)))

lemma sat_ren (M : ZFSet.{u}) {n} (φ : SetFormula n) : ∀ {m} (f : Fin n → Fin m) (env : Fin m → ZFSet.{u}),
    sat M (ren φ f) env ↔ sat M φ (env ∘ f) := by
  induction φ with
  | eq i j => intros; exact Iff.rfl
  | mem i j => intros; exact Iff.rfl
  | neg φ ih => intro m f env; exact not_congr (ih f env)
  | conj φ ψ ih1 ih2 => intro m f env; exact and_congr (ih1 f env) (ih2 f env)
  | ex φ ih =>
    intro m f env
    simp only [ren, sat]
    refine exists_congr fun x => and_congr Iff.rfl ?_
    rw [ih]
    have : (Fin.cons x env : Fin (m+1) → ZFSet) ∘ (Fin.cons 0 (Fin.succ ∘ f) : Fin (_+1) → Fin (m+1)) = Fin.cons x (env ∘ f) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [this]

lemma abs {M N : ZFSet.{u}} (hM : M.IsTransitive) (hMN : M ⊆ N) {n} {φ : SetFormula n} (h : IsDelta0 φ) :
    ∀ env : Fin n → ZFSet.{u}, (∀ i, env i ∈ M) → (sat M φ env ↔ sat N φ env) := by
  induction h with
  | eq i j => intros; exact Iff.rfl
  | mem i j => intros; exact Iff.rfl
  | neg _ ih => intro env he; exact not_congr (ih env he)
  | conj _ _ ih1 ih2 => intro env he; exact and_congr (ih1 env he) (ih2 env he)
  | bex b _ ih =>
    intro env he
    simp only [sat, Fin.cons_zero, Fin.cons_succ]
    have he' : ∀ x ∈ env b, ∀ i, (Fin.cons x env : Fin (_+1) → ZFSet) i ∈ M := by
      intro x hx i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hM.mem_trans hx (he b)
      · simpa using he j
    constructor
    · rintro ⟨x, _, hx, hs⟩
      have hxM := hM.mem_trans hx (he b)
      exact ⟨x, hMN hxM, hx, (ih _ (he' x hx)).1 hs⟩
    · rintro ⟨x, _, hx, hs⟩
      have hxM := hM.mem_trans hx (he b)
      exact ⟨x, hxM, hx, (ih _ (he' x hx)).2 hs⟩

lemma sepL {a : Ordinal.{u}} (ha : Order.IsSuccLimit a) {b} (hb : b < a) (k : ℕ) (φ : SetFormula (k+1))
    (p : Fin k → ZFSet.{u}) (hp : ∀ i, p i ∈ L b) (s : ZFSet.{u})
    (hs : ∀ z, z ∈ s ↔ z ∈ L b ∧ sat (L b) φ (Fin.cons z p)) : s ∈ L a := by
  refine (memL ha _).2 ⟨b+1, ha.add_one_lt hb, ?_⟩
  have e : s = ZFSet.sep (fun x => sat (L b) φ (Fin.cons x p)) (L b) := by
    ext z; rw [hs, ZFSet.mem_sep]
  rw [e, LS]; exact defsep _ _ _ _ hp

lemma two {a : Ordinal.{u}} (ha : Order.IsSuccLimit a) {x y : ZFSet.{u}} (hx : x ∈ L a) (hy : y ∈ L a) :
    ∃ b < a, x ∈ L b ∧ y ∈ L b := by
  obtain ⟨b, hb, hx⟩ := (memL ha _).1 hx
  obtain ⟨c, hc, hy⟩ := (memL ha _).1 hy
  exact ⟨max b c, max_lt hb hc, mono (le_max_left _ _) hx, mono (le_max_right _ _) hy⟩

lemma pairL {a : Ordinal.{u}} (ha : Order.IsSuccLimit a) {x y : ZFSet.{u}} (hx : x ∈ L a) (hy : y ∈ L a) :
    ({x, y} : ZFSet.{u}) ∈ L a := by
  obtain ⟨b, hb, hx, hy⟩ := two ha hx hy
  refine sepL ha hb 2 (.neg (.conj (.neg (.eq 0 1)) (.neg (.eq 0 2)))) ![x, y]
    (fun i => by fin_cases i <;> assumption) _ (fun z => ?_)
  change _ ↔ _ ∧ ¬ (¬ z = x ∧ ¬ z = y)
  rw [ZFSet.mem_pair, ← not_or, not_not]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  rcases h with rfl | rfl <;> assumption

lemma unionL {a : Ordinal.{u}} (ha : Order.IsSuccLimit a) {x : ZFSet.{u}} (hx : x ∈ L a) :
    ZFSet.sUnion x ∈ L a := by
  obtain ⟨b, hb, hx⟩ := (memL ha _).1 hx
  refine sepL ha hb 1 (.ex (.conj (.mem 0 2) (.mem 1 0))) ![x]
    (fun i => by fin_cases i; assumption) _ (fun z => ?_)
  change _ ↔ _ ∧ ∃ w ∈ L b, w ∈ x ∧ z ∈ w
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨w, hw, hz⟩
    have hwb := (trans b).mem_trans hw hx
    exact ⟨(trans b).mem_trans hz hwb, w, hwb, hw, hz⟩
  · rintro ⟨_, w, _, hw, hz⟩; exact ⟨w, hw, hz⟩

lemma interL {a : Ordinal.{u}} (ha : Order.IsSuccLimit a) {x y : ZFSet.{u}} (hx : x ∈ L a) (hy : y ∈ L a) :
    x ∩ y ∈ L a := by
  obtain ⟨b, hb, hx, hy⟩ := two ha hx hy
  refine sepL ha hb 2 (.conj (.mem 0 1) (.mem 0 2)) ![x, y]
    (fun i => by fin_cases i <;> assumption) _ (fun z => ?_)
  change _ ↔ _ ∧ (z ∈ x ∧ z ∈ y)
  rw [ZFSet.mem_inter]
  exact ⟨fun h => ⟨(trans b).mem_trans h.1 hx, h⟩, And.right⟩

lemma dsep {a : Ordinal.{u}} (ha : Order.IsSuccLimit a) (k : ℕ) (φ : SetFormula (k+1)) (p : Fin k → ZFSet.{u})
    (x : ZFSet.{u}) (hφ : IsDelta0 φ) (hp : ∀ i, p i ∈ L a) (hx : x ∈ L a) :
    ZFSet.sep (fun z => sat (L a) φ (Fin.cons z p)) x ∈ L a := by
  have : ∃ b < a, x ∈ L b ∧ ∀ i, p i ∈ L b := by
    clear φ hφ
    induction k with
    | zero =>
      obtain ⟨b, hb, h⟩ := (memL ha _).1 hx
      exact ⟨b, hb, h, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨b, hb, h, h'⟩ := ih (Fin.tail p) (fun i => hp _)
      obtain ⟨c, hc, h0⟩ := (memL ha _).1 (hp 0)
      refine ⟨max b c, max_lt hb hc, mono (le_max_left _ _) h, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact mono (le_max_right _ _) h0
      · exact mono (le_max_left _ _) (h' j)
  obtain ⟨b, hb, hx', hp'⟩ := this
  let f : Fin (k+1) → Fin (k+2) := Fin.cons 0 (fun i => i.succ.succ)
  refine sepL ha hb (k+1) (.conj (.mem 0 1) (ren φ f)) (Fin.cons x p)
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx'
      · simpa using hp' j) _ (fun z => ?_)
  change _ ↔ _ ∧ (z ∈ x ∧ sat (L b) (ren φ f) (Fin.cons z (Fin.cons x p)))
  have e : (Fin.cons z (Fin.cons x p) : Fin (k+2) → ZFSet) ∘ f = Fin.cons z p := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [f]
  rw [ZFSet.mem_sep, sat_ren, e]
  have key : z ∈ x → (sat (L b) φ (Fin.cons z p) ↔ sat (L a) φ (Fin.cons z p)) := by
    intro hz
    refine abs (trans b) (mono hb.le) hφ _ (fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (trans b).mem_trans hz hx'
    · simpa using hp' j
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(trans b).mem_trans h1 hx', h1, (key h1).2 h2⟩
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, (key h1).1 h2⟩

lemma fin (n : ℕ) : {x | x ∈ L (n : Ordinal.{u})}.Finite := by
  induction n with
  | zero => simp [L0]
  | succ n ih =>
    have : {x | x ∈ L ((n+1 : ℕ) : Ordinal.{u})} ⊆ ZFSet.sep (fun x => ∀ y ∈ x, y ∈ L (n : Ordinal.{u})) (ZFSet.powerset (L (n : Ordinal.{u}))) := by
      intro x hx
      simp only [Set.mem_setOf_eq, Nat.cast_add, Nat.cast_one, LS, memDef] at hx
      simp only [SetLike.mem_coe, ZFSet.mem_sep, ZFSet.mem_powerset]
      exact ⟨hx.1, fun y hy => hx.1 hy⟩
    refine Set.Finite.subset ?_ this
    have h2 : (fun x : ZFSet.{u} => {y | y ∈ x}) ⁻¹' {s | s ⊆ {x | x ∈ L (n : Ordinal.{u})}} |>.Finite := by
      refine Set.Finite.preimage ?_ ih.finite_subsets
      intro x _ y _ h
      ext z
      exact Set.ext_iff.1 h z
    refine h2.subset (fun x hx => ?_)
    simp only [SetLike.mem_coe, ZFSet.mem_sep, ZFSet.mem_powerset] at hx
    exact fun y hy => hx.1 hy

lemma om : IsAdmissible (Ordinal.omega0 : Ordinal.{u}) := by
  have hl := Ordinal.isSuccLimit_omega0
  refine ⟨hl, fun k φ p a _ _ ha H => ?_⟩
  obtain ⟨b, hb, ha⟩ := (memL hl _).1 ha
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hb
  have afin : {x | x ∈ a}.Finite := (fin n).subset (fun x hx => (trans _).mem_trans hx ha)
  have : ∃ N : ℕ, ∀ x ∈ {x | x ∈ a}, ∃ y ∈ L (N : Ordinal.{u}), sat (L Ordinal.omega0) φ (Fin.cons x (Fin.cons y p)) := by
    refine Set.Finite.induction_on_subset (motive := fun s _ => ∃ N : ℕ, ∀ x ∈ s, ∃ y ∈ L (N : Ordinal.{u}), sat (L Ordinal.omega0) φ (Fin.cons x (Fin.cons y p))) _ afin ⟨0, by simp⟩ ?_
    intro x s hx _ _ ⟨N, hN⟩
    obtain ⟨y, hy, hs⟩ := H x hx
    obtain ⟨c, hc, hy⟩ := (memL hl _).1 hy
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hc
    refine ⟨max N m, fun z hz => ?_⟩
    rcases hz with rfl | hz
    · exact ⟨y, mono (by exact_mod_cast le_max_right N m) hy, hs⟩
    · obtain ⟨y', h1, h2⟩ := hN z hz
      exact ⟨y', mono (by exact_mod_cast le_max_left N m) h1, h2⟩
  obtain ⟨N, hN⟩ := this
  refine ⟨L (N : Ordinal.{u}), (memL hl _).2 ⟨(N : Ordinal)+1, hl.add_one_lt (Ordinal.natCast_lt_omega0 N), ?_⟩, hN⟩
  rw [LS, memDef]
  refine ⟨fun _ h => h, 0, .eq 0 0, Fin.elim0, fun i => i.elim0, ?_⟩
  ext z; simp [sat]

end OMA_H_S

open OMA.S_mo_507586 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_507586.main := by
  refine ⟨trans, ?_, ?_, ?_, om⟩
  · intro a ha x
    constructor
    · rintro ⟨hx, ho⟩
      obtain ⟨b, hb, e⟩ := Ordinal.mem_toZFSet_iff.1 ((ords a).1 x hx ho)
      exact ⟨b, hb, e.symm⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(ords a).2 b hb, ZFSet.isOrdinal_toZFSet b⟩
  · intro a ha
    exact ⟨fun x hx y hy => pairL ha hx hy, fun x hx => unionL ha hx, fun x hx y hy => interL ha hx hy,
      fun k φ p x h hp hx => dsep ha k φ p x h hp hx⟩
  · intro a had A hA
    have ha := had.1
    have r_am : AlphaRegular a A → Amenable a A := by
      intro hr U hU
      obtain ⟨b, hb, hU'⟩ := (memL ha _).1 hU
      have e : A ∩ U = (A ∩ b.toZFSet) ∩ U := by
        ext z
        simp only [ZFSet.mem_inter]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨c, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (hA h1)
          exact ⟨⟨h1, (ords b).1 _ ((trans b).mem_trans h2 hU') (ZFSet.isOrdinal_toZFSet c)⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      rw [e]
      exact interL ha (hr b hb).1 hU
    have am_r : Amenable a A → AlphaRegular a A := fun h g hg =>
      ⟨h _ ((ords a).2 g hg), g, hg, fun z hz => (ZFSet.mem_inter.1 hz).2⟩
    refine ⟨⟨r_am, am_r⟩, ?_, ?_⟩
    · rintro h U ⟨hU, g, hg, hs⟩
      exact ⟨h U hU, g, hg, fun z hz => hs (ZFSet.mem_inter.1 hz).2⟩
    · intro h
      exact r_am (fun g hg => h _ ⟨(ords a).2 g hg, g, hg, fun _ h => h⟩)
