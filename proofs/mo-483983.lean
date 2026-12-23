import OMAStatements.S_mo_483983

open OMA.S_mo_483983 Function Set
namespace OMA.P483983

abbrev CI {A B : Type*} [PartialOrder A] [PartialOrder B] (a : A) (b : B) := Iic a ≃o Iic b
abbrev CN (A B : Type*) [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B] : Prop :=
  ∀ b : B, b ≠ ⊥ → ∃ a : A, ∃ c ≤ b, c ≠ ⊥ ∧ Nonempty (CI a c)

private lemma coneDensity {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (h : ForcesSameExtension A B) : CN A B := by
  classical
  intro b hb; obtain ⟨f, hf⟩ := h
  let v (r : B → A) := ⨅ x : B, bihimp (f (r x)) x
  have ⟨r, hr⟩ : ∃ r, b ⊓ v r ≠ ⊥ := by
    by_contra! hn; exact hb (by rw [← inf_top_eq b, ← hf, inf_iSup_eq]; exact iSup_eq_bot.mpr hn)
  let c := b ⊓ v r
  have he (x : B) : c ⊓ f (r x) = c ⊓ x := by
    have hc : c ≤ bihimp (f (r x)) x := inf_le_right.trans (iInf_le _ x)
    exact le_antisymm (le_inf inf_le_left (le_himp_iff.mp (hc.trans inf_le_right)))
      (le_inf inf_le_left (le_himp_iff.mp (hc.trans inf_le_left)))
  let k : A := ⨆ x : {x : A // c ⊓ f x = ⊥}, (x : A)
  have hk : c ⊓ f k = ⊥ := by rw [map_iSup, inf_iSup_eq]; exact iSup_eq_bot.mpr fun i => i.2
  have hle {x y : A} (hx : x ≤ kᶜ) (hxy : c ⊓ f x ≤ c ⊓ f y) : x ≤ y := by
    have hd : c ⊓ f (x \ y) = ⊥ := by
      rw [_root_.sdiff_eq, map_inf, map_compl, ← inf_assoc]
      exact bot_unique ((inf_le_inf_right _ (hxy.trans inf_le_right)).trans_eq inf_compl_eq_bot)
    exact sdiff_eq_bot_iff.mp (bot_unique ((le_inf (le_iSup (fun z : {z : A // c ⊓ f z = ⊥} => (z : A)) ⟨_, hd⟩)
      (sdiff_le.trans hx)).trans_eq inf_compl_eq_bot))
  have htop : c ⊓ f kᶜ = c := by
    rw [map_compl, ← _root_.sdiff_eq, sdiff_eq_self_iff_disjoint, disjoint_iff_inf_le, inf_comm, hk]
  let g : Iic kᶜ → Iic c := fun x => ⟨c ⊓ f x, inf_le_left⟩
  refine ⟨kᶜ, c, inf_le_left, hr, ⟨⟨Equiv.ofBijective g ⟨fun x y h => Subtype.ext (le_antisymm
    (hle x.2 (congrArg Subtype.val h).le) (hle y.2 (congrArg Subtype.val h.symm).le)),
    fun x => ⟨⟨r x ⊓ kᶜ, inf_le_right⟩, Subtype.ext (by
      change c ⊓ f (r x ⊓ kᶜ) = _
      rw [map_inf, inf_comm (f (r x)), ← inf_assoc, htop, he, inf_eq_right.mpr x.2])⟩⟩,
    fun {x y} => ⟨hle x.2, fun hxy => inf_le_inf_left _ (inf_eq_left.mp (by rw [← map_inf, inf_eq_left.mpr (show x.1 ≤ y.1 from hxy)]))⟩⟩⟩⟩

private noncomputable def cutCone {A B : Type*} [PartialOrder A] [PartialOrder B]
    {a : A} {b : B} (e : CI a b) {x : A} (hx : x ≤ a) : CI x (e ⟨x, hx⟩).1 where
  toFun y := ⟨(e ⟨y.1, y.2.trans hx⟩).1, e.monotone (show (⟨y.1, y.2.trans hx⟩ : Iic a) ≤ ⟨x, hx⟩ from y.2)⟩
  invFun y := ⟨(e.symm ⟨y.1, y.2.trans (e ⟨x, hx⟩).2⟩).1, by
    exact Subtype.coe_le_coe.mpr (by
      simpa only [e.symm_apply_apply] using e.symm.monotone (show (⟨y.1, y.2.trans (e ⟨x, hx⟩).2⟩ : Iic b) ≤ e ⟨x, hx⟩ from y.2))⟩
  left_inv y := by apply Subtype.ext; dsimp only; exact congrArg Subtype.val (e.symm_apply_apply ⟨y.1, y.2.trans hx⟩)
  right_inv y := by apply Subtype.ext; dsimp only; exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1, y.2.trans (e ⟨x, hx⟩).2⟩)
  map_rel_iff' := e.le_iff_le

private lemma nzIic {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    {a : A} {b : B} (e : CI a b) (h : a ≠ ⊥) : b ≠ ⊥ := fun he =>
  h (congrArg Subtype.val (e.injective (e.map_top.trans ((Subtype.ext he : (⊤ : Iic b) = ⊥).trans e.map_bot.symm))))

private lemma nzCone {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    {a : A} {b : B} (e : CI a b) : a ≠ ⊥ ↔ b ≠ ⊥ := ⟨nzIic e, nzIic e.symm⟩

private noncomputable def bunch {A I : Type*} [CompleteBooleanAlgebra A] (f : I → A)
    (hf : Pairwise (Disjoint on f)) : Iic (⨆ i, f i) ≃o ((i : I) → Iic (f i)) where
  toFun x i := ⟨x.1 ⊓ f i, inf_le_right⟩
  invFun x := ⟨⨆ i, (x i).1, iSup_mono fun i => (x i).2⟩
  left_inv x := Subtype.ext (by simp only [← inf_iSup_eq, inf_eq_left.mpr x.2])
  right_inv x := funext fun i => Subtype.ext (by
    change (⨆ j, (x j).1) ⊓ f i = (x i).1; rw [iSup_inf_eq]
    refine le_antisymm (iSup_le fun j => ?_) ((inf_eq_left.mpr (x i).2).symm.le.trans (le_iSup (fun j => (x j).1 ⊓ f i) i))
    by_cases e : j = i; · subst j; exact inf_le_left
    · exact ((hf e).mono_left (x j).2).eq_bot.le.trans bot_le)
  map_rel_iff' {x y} := ⟨fun h => by
    change x.1 ≤ y.1; rw [← inf_eq_left.mpr x.2, inf_iSup_eq]; exact iSup_le fun i => (Subtype.coe_le_coe.mpr (h i)).trans inf_le_left,
    fun h i => inf_le_inf_right _ h⟩

private noncomputable def bunchIso {A B I : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (f : I → A) (g : I → B) (hf : Pairwise (Disjoint on f)) (hg : Pairwise (Disjoint on g))
    (e : ∀ i, CI (f i) (g i)) : CI (⨆ i, f i) (⨆ i, g i) :=
  (bunch f hf).trans ((⟨Equiv.piCongrRight fun i => (e i).toEquiv, fun {_ _} =>
    forall_congr' fun i => (e i).le_iff_le⟩ : ((i : I) → Iic (f i)) ≃o ((i : I) → Iic (g i))).trans (bunch g hg).symm)

private lemma splitOrder {A I : Type*} [CompleteBooleanAlgebra A] [LinearOrder I] [WellFoundedLT I] (f : I → A) :
    let d (i : I) := f i \ ⨆ j : {j // j < i}, f j.1
    (⨆ i, d i) = ⨆ i, f i ∧ Pairwise (Disjoint on d) := by
  let d (i : I) := f i \ ⨆ j : {j // j < i}, f j.1
  refine ⟨le_antisymm (iSup_mono fun _ => sdiff_le) (iSup_le fun i => ?_), ?_⟩
  · induction i using WellFoundedLT.induction with
    | ind i ih =>
      exact (show f i ≤ d i ⊔ ⨆ j : {j // j < i}, f j.1 by rw [sdiff_sup_self]; exact le_sup_left).trans
        (sup_le (le_iSup d i) (iSup_le fun j => ih j j.2))
  · have aux (i j : I) (h : i < j) : Disjoint (d i) (d j) :=
      disjoint_compl_right.mono (sdiff_le.trans (le_iSup (fun k : {k // k < j} => f k.1) ⟨i, h⟩))
        (by dsimp only [d]; rw [_root_.sdiff_eq]; exact inf_le_right)
    exact fun i j h => (lt_or_gt_of_ne h).elim (aux i j) fun hn => (aux j i hn).symm

private lemma zornPieces {X : Type*} (good : X → Prop) (r : X → X → Prop) {s : Set X}
    (hs : ∀ x ∈ s, good x) (hr : s.Pairwise r) :
    ∃ t : Set X, s ⊆ t ∧ Maximal (fun u => (∀ x ∈ u, good x) ∧ u.Pairwise r) t :=
  zorn_subset_nonempty {u : Set X | (∀ x ∈ u, good x) ∧ u.Pairwise r}
    (fun c hc hchain _ => ⟨⋃₀ c, ⟨fun _ ha => let ⟨_, hu, hau⟩ := mem_sUnion.mp ha; (hc hu).1 _ hau,
      fun _ ha _ hb hab => let ⟨_, hu, hau⟩ := mem_sUnion.mp ha; let ⟨_, hv, hbv⟩ := mem_sUnion.mp hb
        (hchain.total hu hv).elim (fun h => (hc hv).2 (h hau) hbv hab) fun h => (hc hu).2 hau (h hbv) hab⟩,
      fun _ hu => subset_sUnion_of_mem hu⟩) s ⟨hs, hr⟩

private lemma memPieces {X : Type*} {good : X → Prop} {r : X → X → Prop} {t : Set X}
    (ht : Maximal (fun u => (∀ x ∈ u, good x) ∧ u.Pairwise r) t)
    (sym : ∀ {x y}, r x y → r y x) {x : X} (hx : good x) (hr : ∀ y ∈ t, r x y) : x ∈ t :=
  ht.2 ⟨fun _ hy => (mem_insert_iff.mp hy).elim (· ▸ hx) (ht.1.1 _),
    fun a ha b hb hab => (mem_insert_iff.mp ha).elim (fun hax => (mem_insert_iff.mp hb).elim
      (fun hbx => (hab (hax.trans hbx.symm)).elim) fun hb => hax.symm ▸ hr b hb)
      fun ha => (mem_insert_iff.mp hb).elim (fun hbx => hbx.symm ▸ sym (hr a ha)) fun hb => ht.1.2 ha hb hab⟩
    (subset_insert x t) (mem_insert x t)

private lemma fillPieces {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    {a₀ : A} {b₀ : B} (e₀ : CI a₀ b₀)
    (h : ∀ b : B, b ≤ b₀ᶜ → b ≠ ⊥ → ∃ a ≤ a₀, ∃ c ≤ b, c ≠ ⊥ ∧ Nonempty (CI a c)) :
    ∃ T : Set (A × B), (⨆ i : T, i.1.1) = a₀ ∧ (⨆ i : T, i.1.2) = ⊤ ∧
      Pairwise (Disjoint on fun i : T => i.1.2) ∧ ∀ i : T, Nonempty (CI i.1.1 i.1.2) := by
  obtain ⟨T, hst, ht⟩ := zornPieces (fun p : A × B => p.1 ≤ a₀ ∧ Nonempty (CI p.1 p.2))
    (fun p q => Disjoint p.2 q.2) (s := {(a₀, b₀)}) (fun _ hp => by subst hp; exact ⟨le_rfl, ⟨e₀⟩⟩) (pairwise_singleton _ _)
  have h₀ : (a₀, b₀) ∈ T := hst rfl
  refine ⟨T, le_antisymm (iSup_le fun i => (ht.1.1 i i.2).1) (le_iSup (fun i : T => i.1.1) ⟨_, h₀⟩), ?_,
    fun i j hij => ht.1.2 i.2 j.2 fun h => hij (Subtype.ext h), fun i => (ht.1.1 i i.2).2⟩
  by_contra hn
  obtain ⟨x, hx, y, hy, hyn, he⟩ := h (⨆ i : T, i.1.2)ᶜ (compl_le_compl (le_iSup (fun i : T => i.1.2) ⟨_, h₀⟩))
    fun h => hn (compl_eq_bot.mp h)
  have hp : (x, y) ∈ T := memPieces ht (fun h => h.symm) ⟨hx, he⟩ fun q hq =>
    disjoint_compl_left.mono hy (le_iSup (fun i : T => i.1.2) ⟨q, hq⟩)
  exact hyn (disjoint_self.mp (disjoint_compl_left.mono hy (le_iSup (fun i : T => i.1.2) ⟨_, hp⟩)))

private lemma commonPieces {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (nearAB : CN A B) (nearBA : CN B A) :
    ∃ a₀ : A, ∃ b₀ : B, ∃ _ : CI a₀ b₀,
      (∀ b : B, b ≤ b₀ᶜ → b ≠ ⊥ → ∃ a ≤ a₀, ∃ c ≤ b, c ≠ ⊥ ∧ Nonempty (CI a c)) ∧
      (∀ a : A, a ≤ a₀ᶜ → a ≠ ⊥ → ∃ x ≤ a₀, ∃ c ≤ a, c ≠ ⊥ ∧ Nonempty (CI x c)) := by
  classical
  obtain ⟨T, _, ht⟩ := zornPieces (fun p : A × B => Nonempty (CI p.1 p.2))
    (fun p q => Disjoint p.1 q.1 ∧ Disjoint p.2 q.2) (s := ∅) (by simp) (by simp)
  let a (i : T) := i.1.1; let b (i : T) := i.1.2; let a₀ := ⨆ i, a i; let b₀ := ⨆ i, b i
  have hpair : ∀ ⦃i j : T⦄, i ≠ j → Disjoint (a i) (a j) ∧ Disjoint (b i) (b j) :=
    fun {_ _} h => ht.1.2 (Subtype.prop _) (Subtype.prop _) fun e => h (Subtype.ext e)
  let e₀ : CI a₀ b₀ := bunchIso a b (fun _ _ h => (hpair h).1) (fun _ _ h => (hpair h).2) fun i => (ht.1.1 i i.2).some
  have imp {x : A} {y : B} (he : CI x y) (hx : x ≤ a₀ᶜ) (hy : y ≤ b₀ᶜ) (hn : x ≠ ⊥) : False := by
    have hp : (x, y) ∈ T := memPieces ht (fun h => ⟨h.1.symm, h.2.symm⟩) ⟨he⟩
      fun q hq => ⟨disjoint_compl_left.mono hx (le_iSup a ⟨q, hq⟩), disjoint_compl_left.mono hy (le_iSup b ⟨q, hq⟩)⟩
    exact hn (disjoint_self.mp (disjoint_compl_left.mono hx (le_iSup a ⟨(x, y), hp⟩)))
  refine ⟨a₀, b₀, e₀, fun q hq hqn => ?_, fun q hq hqn => ?_⟩
  · obtain ⟨x, y, hy, hyn, ⟨e⟩⟩ := nearAB q hqn
    have hn : x ⊓ a₀ ≠ ⊥ := fun hh => imp e (disjoint_iff.mpr hh).le_compl_right (hy.trans hq) ((nzCone e).mpr hyn)
    let f := cutCone e (x := x ⊓ a₀) inf_le_left
    exact ⟨x ⊓ a₀, inf_le_right, _, (e ⟨x ⊓ a₀, inf_le_left⟩).2.trans hy, (nzCone f).mp hn, ⟨f⟩⟩
  · obtain ⟨y, x, hx, hxn, ⟨e⟩⟩ := nearBA q hqn
    have hn : y ⊓ b₀ ≠ ⊥ := fun hh => imp e.symm (hx.trans hq) (disjoint_iff.mpr hh).le_compl_right hxn
    let f := cutCone e (x := y ⊓ b₀) inf_le_left
    exact ⟨_, (e₀.symm ⟨y ⊓ b₀, inf_le_right⟩).2, _, (e ⟨y ⊓ b₀, inf_le_left⟩).2.trans hx,
      (nzCone f).mp hn, ⟨(cutCone e₀.symm (x := y ⊓ b₀) inf_le_right).symm.trans f⟩⟩

private structure RI (B : Type*) where
  val : Set B

private lemma rows {A B I : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (a : I → A) (b : I → B) (hb : Pairwise (Disjoint on b)) (hbs : (⨆ i, b i) = ⊤) (e : ∀ i, CI (a i) (b i)) :
    ∃ (f : RI B → A) (g : RI B → B) (d : RI B → A),
      (⨆ i, f i) = (⨆ i, a i) ∧ (⨆ i, g i) = ⊤ ∧ Pairwise (Disjoint on g) ∧
      (∀ i, Nonempty (CI (f i) (g i))) ∧ (⨆ i, d i) = ⊤ ∧ Pairwise (Disjoint on d) ∧
      ∀ i j, d j ≤ f i ∨ Disjoint (d j) (f i) := by
  classical
  obtain ⟨oI, wfI⟩ := exists_wellFoundedLT I
  let p (q : B) (i : I) : A := ((e i).symm ⟨q ⊓ b i, inf_le_right⟩).1
  let F (q : B) : A := ⨆ i, p q i
  have hF : Monotone F := fun _ _ h => iSup_mono fun i => (e i).symm.monotone (inf_le_inf_right _ h)
  have hFtop : F ⊤ = ⨆ i, a i := congrArg iSup (funext fun i =>
    congrArg Subtype.val ((congrArg (e i).symm (Subtype.ext (top_inf_eq (b i)) : (⟨(⊤ : B) ⊓ b i, inf_le_right⟩ : Iic (b i)) = ⊤)).trans (e i).symm.map_top))
  have hFbot : F ⊥ = ⊥ := iSup_eq_bot.mpr fun i =>
    congrArg Subtype.val ((congrArg (e i).symm (Subtype.ext (bot_inf_eq (b i)) : (⟨(⊥ : B) ⊓ b i, inf_le_right⟩ : Iic (b i)) = ⊥)).trans (e i).symm.map_bot)
  let d (q : B) (i : I) := p q i \ ⨆ j : {j // j < i}, p q j.1
  have hd (q : B) (i : I) : d q i ≤ a i := sdiff_le.trans ((e i).symm ⟨q ⊓ b i, inf_le_right⟩).2
  let u (q : B) (i : I) : B := (e i ⟨d q i, hd q i⟩).1
  let G (q : B) := ⨆ i, u q i
  have hG (q : B) : G q ≤ q := iSup_le fun i => by
    have h := (e i).monotone (show (⟨d q i, hd q i⟩ : Iic (a i)) ≤ (e i).symm ⟨q ⊓ b i, inf_le_right⟩ from sdiff_le)
    rw [OrderIso.apply_symm_apply] at h; exact (show u q i ≤ q ⊓ b i from h).trans inf_le_left
  have hFG (q : B) : Nonempty (CI (F q) (G q)) := by
    obtain ⟨hds, hdd⟩ := splitOrder (p q)
    rw [← show (⨆ i, d q i) = F q from hds]
    exact ⟨bunchIso (d q) (u q) hdd (fun _ _ h => (hb h).mono (e _ _).2 (e _ _).2) fun i => cutCone (e i) (hd q i)⟩
  have hGzero {q : B} (hq : G q = ⊥) : q = ⊥ := by
    obtain ⟨eq⟩ := hFG q
    have hFq : F q = ⊥ := not_not.mp fun h => nzIic eq h hq
    rw [← inf_top_eq q, ← hbs, inf_iSup_eq]
    exact iSup_eq_bot.mpr fun i => by
      have h' := congrArg (e i) (Subtype.ext (iSup_eq_bot.mp hFq i) : (e i).symm ⟨q ⊓ b i, inf_le_right⟩ = ⊥)
      rw [OrderIso.apply_symm_apply, (e i).map_bot] at h'; exact congrArg Subtype.val h'
  obtain ⟨o, wf⟩ := exists_wellFoundedLT (RI B)
  let Q : RI B → B := WellFoundedLT.fix fun (k : RI B) rec => (⨆ j : {j // j < k}, G (rec j.1 j.2))ᶜ
  have hQ (k : RI B) : Q k = (⨆ j : {j // j < k}, G (Q j.1))ᶜ := WellFoundedLT.fix_eq _ k
  let g (k : RI B) := G (Q k); let f (k : RI B) := F (Q k)
  have gDis (i j : RI B) (h : i < j) : Disjoint (g i) (g j) :=
    disjoint_compl_right.mono (le_iSup (fun k : {k // k < j} => g k.1) ⟨i, h⟩) ((hG (Q j)).trans_eq (hQ j))
  have hgp : Pairwise (Disjoint on g) := fun i j h => (lt_or_gt_of_ne h).elim (gDis i j) fun hn => (gDis j i hn).symm
  have ⟨k, hk⟩ : ∃ k, g k = ⊥ := by
    by_contra! hn
    have hin : Injective g := fun i j he => by_contra fun hne => by
      have hdj : Disjoint (g i) (g j) := hgp hne; rw [he] at hdj; exact hn j (disjoint_self.mp hdj)
    have hin' : Injective (fun s : Set B => g ⟨s⟩) := fun _ _ he => congrArg RI.val (hin he)
    exact not_le_of_gt (Cardinal.cantor (Cardinal.mk B)) (Cardinal.mk_set ▸ Cardinal.mk_le_of_injective hin')
  have hkQ := hGzero hk
  have hanti : Antitone Q := fun i j h => by
    rw [hQ i, hQ j]; exact compl_le_compl (iSup_le fun k => le_iSup (fun l : {l // l < j} => g l.1) ⟨k.1, k.2.trans_le h⟩)
  let m := (wellFounded_lt : WellFounded ((· < ·) : RI B → RI B → Prop)).min univ ⟨⟨∅⟩, mem_univ _⟩
  have hmQ : Q m = ⊤ := by
    rw [hQ, iSup_eq_bot.mpr fun j => ((wellFounded_lt : WellFounded ((· < ·) : RI B → RI B → Prop)).not_lt_min univ (mem_univ j.1) j.2).elim, compl_bot]
  let pc (i : RI B) := (f i)ᶜ
  let d' (i : RI B) := pc i \ ⨆ j : {j // j < i}, pc j.1
  obtain ⟨hds, hdd⟩ := splitOrder pc
  refine ⟨f, g, d', le_antisymm (hFtop ▸ iSup_le fun _ => hF le_top) ((hFtop.symm.trans (congrArg F hmQ).symm).le.trans (le_iSup f m)),
    top_unique ((compl_eq_bot.mp ((hQ k).symm.trans hkQ)).ge.trans (iSup_le fun j => le_iSup g j.1)),
    hgp, fun i => hFG (Q i), hds.trans (top_unique ((show pc k = ⊤ by simp [pc, f, hkQ, hFbot]).ge.trans (le_iSup pc k))), hdd, fun i j => ?_⟩
  by_cases hh : i < j
  · left; rw [show d' j = pc j ⊓ (⨆ l : {l // l < j}, pc l.1)ᶜ from _root_.sdiff_eq]
    exact inf_le_right.trans (by simpa only [pc, compl_compl] using compl_le_compl (le_iSup (fun l : {l // l < j} => pc l.1) ⟨i, hh⟩))
  · exact Or.inr (disjoint_compl_left.mono sdiff_le (hF (hanti (le_of_not_gt hh))))

private lemma partitionTransfer {A B I J : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (f : I → A) (g : I → B) (c : J → A) (hfc : (⨆ i, f i) = (⨆ j, c j))
    (hgs : (⨆ i, g i) = ⊤) (hgd : Pairwise (Disjoint on g)) (hcd : Pairwise (Disjoint on c))
    (e : ∀ i, CI (f i) (g i)) (stable : ∀ i j, c j ≤ f i ∨ Disjoint (c j) (f i)) :
    ∃ t : Set (NonzeroConditions B), IsLotteryAntichain t ∧
      (∀ b ∈ t, ∃ j, c j ≠ ⊥ ∧ Nonempty (CI (c j) (b : B))) ∧
      (∀ j, c j ≠ ⊥ → ∃ b ∈ t, Nonempty (CI (c j) (b : B))) := by
  classical
  let u (i : I) (j : J) : Iic (f i) := ⟨c j ⊓ f i, inf_le_right⟩
  let v (i : I) (j : J) : Iic (g i) := e i (u i j)
  let x (k : I × J) : B := (v k.1 k.2).1
  have hx (i : I) : (⨆ j, (v i j).1) = g i := by
    have hu : (⨆ j, u i j) = ⊤ := top_unique ((show (⨆ j, (u i j).1) = f i by
      change (⨆ j, c j ⊓ f i) = f i; rw [← iSup_inf_eq, ← hfc, inf_eq_right.mpr (le_iSup f i)]).ge.trans
      (iSup_le fun j => (le_iSup (u i) j : u i j ≤ ⨆ k, u i k)))
    have hle : (⨆ j, (v i j).1) ≤ g i := iSup_le fun j => (v i j).2
    refine le_antisymm hle ?_
    have huv : (⨆ j, v i j) ≤ (⟨_, hle⟩ : Iic (g i)) := iSup_le fun j => le_iSup (fun j => (v i j).1) j
    rwa [← (e i).map_iSup, hu, (e i).map_top] at huv
  have hxs : (⨆ k, x k) = ⊤ := top_unique (hgs ▸ iSup_le fun i => hx i ▸ iSup_le fun j => le_iSup x (i, j))
  have hxd : Pairwise (Disjoint on x) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    by_cases hi : i = i'
    · subst i'
      have hn : u i j ⊓ u i j' = ⊥ := Subtype.ext ((hcd fun e => h (congrArg (Prod.mk i) e)).mono inf_le_left inf_le_left).eq_bot
      exact disjoint_iff.mpr (congrArg Subtype.val (by change e i (u i j) ⊓ e i (u i j') = _; rw [← (e i).map_inf, hn, (e i).map_bot]))
    · exact (hgd hi).mono (v i j).2 (v i' j').2
  let t : Set (NonzeroConditions B) := {b | ∃ k, x k = (b : B)}
  refine ⟨t, ⟨fun a ⟨i, hi⟩ b ⟨j, hj⟩ hab hnd => hnd (hi ▸ hj ▸ hxd fun h => hab (Subtype.ext (hi.symm.trans (h ▸ hj)))),
    fun s hs hi => Subset.antisymm hi fun b hb => by_contra fun hn => b.2 (by
      rw [← inf_top_eq (b : B), ← hxs, inf_iSup_eq]
      exact iSup_eq_bot.mpr fun k => if hk : x k = ⊥ then by rw [hk, inf_bot_eq]
        else (not_not.mp (hs hb (hi ⟨k, rfl⟩) fun he => hn (he ▸ (⟨k, rfl⟩ : (⟨x k, hk⟩ : NonzeroConditions B) ∈ t)))).eq_bot)⟩,
    fun b ⟨⟨i, j⟩, he⟩ => ?_, fun j hj => ?_⟩
  · let ec : CI (c j ⊓ f i) (x (i, j)) := cutCone (e i) (x := c j ⊓ f i) inf_le_right
    have hn : c j ⊓ f i ≠ ⊥ := (nzCone ec).mpr (he ▸ b.2)
    have hcf : c j ⊓ f i = c j := (stable i j).elim inf_eq_left.mpr fun hd => (hn hd.eq_bot).elim
    exact ⟨j, hcf ▸ hn, hcf ▸ he ▸ ⟨ec⟩⟩
  · have ⟨i, hi⟩ : ∃ i, c j ≤ f i := by
      by_contra! hn
      have hc : c j = c j ⊓ ⨆ i, f i := (inf_eq_left.mpr (hfc ▸ le_iSup c j)).symm
      exact hj (by rw [hc, inf_iSup_eq]; exact iSup_eq_bot.mpr fun i => ((stable i j).resolve_left (hn i)).eq_bot)
    let ec : CI (c j ⊓ f i) (x (i, j)) := cutCone (e i) (x := c j ⊓ f i) inf_le_right
    have hcf : c j ⊓ f i = c j := inf_eq_left.mpr hi
    have he : Nonempty (CI (c j ⊓ f i) (x (i, j))) := ⟨ec⟩
    rw [hcf] at he
    exact ⟨⟨x (i, j), (nzCone ec).mp (hcf.symm ▸ hj)⟩, ⟨(i, j), rfl⟩, he⟩

lemma dis : ¬ (type_of% @OMA.S_mo_483983.main) := by
  classical
  intro h; apply h; intro A B _ _ _ _ hAB hBA
  obtain ⟨a₀, b₀, e₀, ha, hb⟩ := commonPieces (coneDensity hAB) (coneDensity hBA)
  obtain ⟨U, hau, hbu, hdu, heu⟩ := fillPieces e₀ ha
  obtain ⟨V, hav, hbv, hdv, hev⟩ := fillPieces (OrderIso.refl (Iic a₀)) hb
  obtain ⟨fB, gB, dB, hfB, hgB, hgdB, heB, hdB, hddB, hsB⟩ := rows _ _ hdu hbu fun i => (heu i).some
  obtain ⟨fA, gA, dA, hfA, hgA, hgdA, heA, hdA, hddA, hsA⟩ := rows _ _ hdv hbv fun i => (hev i).some
  let c (k : RI A × RI B) := a₀ ⊓ dA k.1 ⊓ dB k.2
  have hcs : (⨆ k, c k) = a₀ := le_antisymm (iSup_le fun _ => inf_le_left.trans inf_le_left)
    (by
      rw [← inf_top_eq a₀, ← hdA, inf_iSup_eq]
      exact iSup_le fun i => by
        rw [← inf_top_eq (a₀ ⊓ dA i), ← hdB, inf_iSup_eq]
        exact iSup_le fun j => le_iSup c (i, j))
  have hcd : Pairwise (Disjoint on c) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hh
    by_cases hi : i = i'
    · subst hi; exact (hddB fun h => hh (congrArg (Prod.mk i) h)).mono inf_le_right inf_le_right
    · exact (hddA hi).mono (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_right)
  obtain ⟨s, hs, hs', hs''⟩ := partitionTransfer fA gA c (hfA.trans (hav.trans hcs.symm)) hgA hgdA hcd (fun i => (heA i).some)
    fun i k => (hsA i k.1).imp (inf_le_left.trans inf_le_right).trans fun h => h.mono_left (inf_le_left.trans inf_le_right)
  obtain ⟨t, ht, ht', ht''⟩ := partitionTransfer fB gB c (hfB.trans (hau.trans hcs.symm)) hgB hgdB hcd (fun i => (heB i).some)
    fun i k => (hsB i k.2).imp inf_le_right.trans fun h => h.mono_left inf_le_right
  exact ⟨s, t, hs, ht, fun a ha => let ⟨k, hk, ⟨e⟩⟩ := hs' a ha; let ⟨b, hb, ⟨e'⟩⟩ := ht'' k hk; ⟨b, hb, ⟨e.symm.trans e'⟩⟩,
    fun b hb => let ⟨k, hk, ⟨e⟩⟩ := ht' b hb; let ⟨a, ha, ⟨e'⟩⟩ := hs'' k hk; ⟨a, ha, ⟨e'.symm.trans e⟩⟩⟩

end OMA.P483983

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483983.main) := OMA.P483983.dis
