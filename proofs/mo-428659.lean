import OMAStatements.S_mo_428659
import Mathlib

namespace OMA.Aux428659

open Finset

def scl (p r : ℚ) (y : ℚ) : ℚ := if y ≤ p then y else p + (y - p) * r

lemma scl_strictMono {p r : ℚ} (hr : 0 < r) : StrictMono (scl p r) := by
  intro x y hxy
  unfold scl
  split_ifs with h1 h2 h2
  · exact hxy
  · push Not at h2; nlinarith
  · exact absurd (hxy.le.trans h2) h1
  · nlinarith

lemma scl_surj {p r : ℚ} (hr : 0 < r) : Function.Surjective (scl p r) := by
  intro y
  by_cases h : y ≤ p
  · exact ⟨y, by simp [scl, h]⟩
  · refine ⟨p + (y - p) / r, ?_⟩
    have : ¬ (p + (y - p) / r ≤ p) := by
      push Not; have : 0 < (y - p) / r := div_pos (by linarith) hr; linarith
    simp only [scl, this, if_false]; field_simp; ring

noncomputable def sclIso (p r : ℚ) (hr : 0 < r) : ℚ ≃o ℚ :=
  (scl_strictMono (p := p) hr).orderIsoOfSurjective _ (scl_surj (p := p) hr)

lemma sclIso_apply (p r : ℚ) (hr : 0 < r) (y : ℚ) : sclIso p r hr y = scl p r y := rfl

lemma homog (A : Finset ℚ) : ∀ (f : ℚ → ℚ), StrictMonoOn f A →
    ∃ g : ℚ ≃o ℚ, ∀ x ∈ A, g x = f x := by
  induction A using Finset.induction_on_max with
  | empty => intro f _; exact ⟨OrderIso.refl ℚ, by simp⟩
  | insert a s ha ih =>
    intro f hf
    obtain ⟨g, hg⟩ := ih f (hf.mono (by intro x hx; simp [hx]))
    obtain ⟨p, hp1, hp2, hp3⟩ : ∃ p, p < g a ∧ p < f a ∧ ∀ x ∈ s, g x ≤ p := by
      by_cases hs : s.Nonempty
      · have hm : s.max' hs ∈ s := s.max'_mem hs
        have hma : s.max' hs < a := ha _ hm
        refine ⟨g (s.max' hs), g.strictMono hma, ?_, fun x hx => g.monotone (s.le_max' x hx)⟩
        rw [hg _ hm]; exact hf (mem_insert_of_mem hm) (mem_insert_self _ _) hma
      · refine ⟨min (g a) (f a) - 1, by linarith [min_le_left (g a) (f a)],
          by linarith [min_le_right (g a) (f a)], fun x hx => absurd ⟨x, hx⟩ hs⟩
    have hr : 0 < (f a - p) / (g a - p) := div_pos (by linarith) (by linarith)
    refine ⟨g.trans (sclIso p _ hr), ?_⟩
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp only [OrderIso.trans_apply, sclIso_apply, scl]
      rw [if_neg (by linarith)]
      have hne : g x - p ≠ 0 := by linarith
      have : (g x - p) * ((f x - p) / (g x - p)) = f x - p := by field_simp
      linarith
    · simp only [OrderIso.trans_apply, sclIso_apply, scl]
      rw [if_pos (hp3 x hx), hg x hx]

variable {E : Type} [AddCommGroup E] [Module (ZMod 2) E]

noncomputable def XE (E : Type) [AddCommGroup E] [Module (ZMod 2) E] (k : ℕ) :
    Submodule (ZMod 2) (Finset ℚ →₀ E) :=
  Finsupp.supported E (ZMod 2) {s : Finset ℚ | s.card = k}

noncomputable def actE (g : ℚ ≃o ℚ) (f : Finset ℚ →₀ E) : Finset ℚ →₀ E :=
  Finsupp.mapDomain (fun s => s.map g.toEquiv.toEmbedding) f

lemma two_M {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (c : M) : c + c = 0 := by
  have : (2 : ZMod 2) • c = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]
  rwa [two_smul] at this

def sel {k : ℕ} (a b : Fin k → ℚ) (I : Finset (Fin k)) : Finset ℚ :=
  univ.image (fun i => if i ∈ I then b i else a i)

noncomputable def cog {k : ℕ} (a b : Fin k → ℚ) (c : E) : Finset ℚ →₀ E :=
  ∑ I : Finset (Fin k), Finsupp.single (sel a b I) c

def Inter {k : ℕ} (a b : Fin k → ℚ) : Prop := (∀ i, a i < b i) ∧ ∀ i j, i < j → b i < a j


lemma Inter.aa {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) {i j : Fin k} (hij : i < j) : a i < a j := (h.1 i).trans (h.2 i j hij)
lemma Inter.bb {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) {i j : Fin k} (hij : i < j) : b i < b j := (h.2 i j hij).trans (h.1 j)
lemma Inter.ab {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) {i j : Fin k} (hij : i ≤ j) : a i < b j := by
  rcases hij.lt_or_eq with hij | rfl
  · exact (h.aa hij).trans (h.1 j)
  · exact h.1 i
lemma Inter.aa_iff {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) {i j : Fin k} : a i < a j ↔ i < j := by
  refine ⟨fun hh => ?_, h.aa⟩
  by_contra hc; push Not at hc
  rcases hc.lt_or_eq with hc | rfl
  · exact lt_asymm hh (h.aa hc)
  · exact lt_irrefl _ hh
lemma Inter.bb_iff {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) {i j : Fin k} : b i < b j ↔ i < j := by
  refine ⟨fun hh => ?_, h.bb⟩
  by_contra hc; push Not at hc
  rcases hc.lt_or_eq with hc | rfl
  · exact lt_asymm hh (h.bb hc)
  · exact lt_irrefl _ hh
lemma Inter.ab_iff {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) {i j : Fin k} : a i < b j ↔ i ≤ j := by
  refine ⟨fun hh => ?_, h.ab⟩
  by_contra hc; push Not at hc
  exact lt_asymm hh (h.2 j i hc)
lemma Inter.ba_iff {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) {i j : Fin k} : b i < a j ↔ i < j := by
  refine ⟨fun hh => ?_, h.2 i j⟩
  by_contra hc; push Not at hc
  exact lt_asymm hh (h.ab hc)
lemma Inter.a_inj {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) : Function.Injective a := fun i j hij => by
  rcases lt_trichotomy i j with c | c | c
  · exact absurd hij (h.aa c).ne
  · exact c
  · exact absurd hij (h.aa c).ne'
lemma Inter.b_inj {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) : Function.Injective b := fun i j hij => by
  rcases lt_trichotomy i j with c | c | c
  · exact absurd hij (h.bb c).ne
  · exact c
  · exact absurd hij (h.bb c).ne'
lemma Inter.ab_ne {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) (i j : Fin k) : a i ≠ b j := by
  intro e
  rcases le_or_gt i j with c | c
  · exact (h.ab c).ne e
  · exact (h.2 j i c).ne' e


lemma inter_orbit {k : ℕ} {a b a' b' : Fin k → ℚ} (h : Inter a b) (h' : Inter a' b') :
    ∃ g : ℚ ≃o ℚ, (∀ i, g (a i) = a' i) ∧ ∀ i, g (b i) = b' i := by
  classical
  let f : ℚ → ℚ := fun x =>
    if hx : ∃ i, a i = x then a' hx.choose else if hx : ∃ i, b i = x then b' hx.choose else x
  have fa : ∀ i, f (a i) = a' i := by
    intro i
    have hx : ∃ j, a j = a i := ⟨i, rfl⟩
    simp only [f, dif_pos hx]
    rw [h.a_inj hx.choose_spec]
  have fb : ∀ i, f (b i) = b' i := by
    intro i
    have hx : ∃ j, b j = b i := ⟨i, rfl⟩
    have hx' : ¬ ∃ j, a j = b i := fun ⟨j, hj⟩ => h.ab_ne j i hj
    simp only [f, dif_neg hx', dif_pos hx]
    rw [h.b_inj hx.choose_spec]
  have hmono : StrictMonoOn f ↑(univ.image a ∪ univ.image b) := by
    intro x hx y hy hxy
    simp only [coe_union, coe_image, coe_univ, Set.image_univ, Set.mem_union,
      Set.mem_range] at hx hy
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [fa, fa]; exact h'.aa_iff.2 (h.aa_iff.1 hxy)
    · rw [fa, fb]; exact h'.ab_iff.2 (h.ab_iff.1 hxy)
    · rw [fb, fa]; exact h'.ba_iff.2 (h.ba_iff.1 hxy)
    · rw [fb, fb]; exact h'.bb_iff.2 (h.bb_iff.1 hxy)
  obtain ⟨g, hg⟩ := homog _ f hmono
  refine ⟨g, fun i => ?_, fun i => ?_⟩
  · rw [hg _ (by simp), fa]
  · rw [hg _ (by simp), fb]

lemma actE_single (g : ℚ ≃o ℚ) (s : Finset ℚ) (c : E) :
    actE g (Finsupp.single s c) = Finsupp.single (s.map g.toEquiv.toEmbedding) c := by
  simp [actE]

lemma actE_sum {ι : Type} (g : ℚ ≃o ℚ) (S : Finset ι) (F : ι → Finset ℚ →₀ E) :
    actE g (∑ i ∈ S, F i) = ∑ i ∈ S, actE g (F i) := by
  simp [actE, Finsupp.mapDomain_finsetSum]

lemma actE_cog {k : ℕ} (g : ℚ ≃o ℚ) (a b : Fin k → ℚ) (c : E) :
    actE g (cog a b c) = cog (fun i => g (a i)) (fun i => g (b i)) c := by
  classical
  unfold cog
  rw [actE_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [actE_single]
  congr 1
  simp only [sel, Finset.map_eq_image, Finset.image_image]
  congr 1
  funext i
  simp only [Function.comp_apply, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
  split_ifs <;> rfl

lemma cog_add {k : ℕ} (a b : Fin k → ℚ) (c d : E) : cog a b (c + d) = cog a b c + cog a b d := by
  simp [cog, Finsupp.single_add, Finset.sum_add_distrib]

lemma cog_zero {k : ℕ} (a b : Fin k → ℚ) : cog a b (0 : E) = 0 := by
  simp [cog]

def Inv (W : Submodule (ZMod 2) (Finset ℚ →₀ E)) : Prop := ∀ g : ℚ ≃o ℚ, ∀ f ∈ W, actE g f ∈ W

noncomputable def Lsp (W : Submodule (ZMod 2) (Finset ℚ →₀ E)) : Submodule (ZMod 2) E :=
  ⨆ s, W.map (Finsupp.lapply s)

lemma exists_delta (A : Finset ℚ) : ∃ δ : ℚ, 0 < δ ∧ ∀ x ∈ A, ∀ y ∈ A, x < y → δ ≤ y - x := by
  classical
  let D := ((A ×ˢ A).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD, ?_, fun x hx y hy hxy => D.min'_le _ ?_⟩
    · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 (D.min'_mem hD)
      rw [← hpe]; simp only [Finset.mem_filter] at hp; linarith [hp.2]
    · exact Finset.mem_image.2 ⟨(x, y), by simp [hx, hy, hxy], rfl⟩
  · refine ⟨1, one_pos, fun x hx y hy hxy => absurd ⟨y - x, Finset.mem_image.2 ⟨(x, y), by simp [hx, hy, hxy], rfl⟩⟩ hD⟩

lemma supp_card {k : ℕ} {v : Finset ℚ →₀ E} (hv : v ∈ XE E k) {t : Finset ℚ} (ht : t ∈ v.support) :
    t.card = k := by
  have := (Finsupp.mem_supported _ _).1 hv ht
  simpa using this

lemma cog_fresh_mem {k : ℕ} {W : Submodule (ZMod 2) (Finset ℚ →₀ E)} (hW : W ≤ XE E k) (hI : Inv W)
    {v : Finset ℚ →₀ E} (hv : v ∈ W) (s : Finset ℚ) (hs : s.card = k) :
    ∃ a b : Fin k → ℚ, Inter a b ∧ cog a b (v s) ∈ W := by
  classical
  let A := v.support.biUnion id ∪ s
  obtain ⟨δ, hδ, hδA⟩ := exists_delta A
  let a : Fin k → ℚ := fun i => s.orderEmbOfFin hs i
  let b : Fin k → ℚ := fun i => a i + δ / 3
  have haA : ∀ i, a i ∈ A := fun i => Finset.mem_union_right _ (s.orderEmbOfFin_mem hs i)
  have ha_inj : Function.Injective a := (s.orderEmbOfFin hs).injective
  have hab : Inter a b := by
    refine ⟨fun i => by simp only [b]; linarith, fun i j hij => ?_⟩
    have h1 : a i < a j := (s.orderEmbOfFin hs).strictMono hij
    have := hδA _ (haA i) _ (haA j) h1
    simp only [b]; linarith
  let φ : Finset (Fin k) → ℚ → ℚ := fun I x => if x ∈ I.image a then x + δ / 3 else x
  have hφ : ∀ I, StrictMonoOn (φ I) ↑A := by
    intro I x hx y hy hxy
    have := hδA x hx y hy hxy
    simp only [φ]; split_ifs <;> linarith
  choose π hπ using fun I => homog A (φ I) (hφ I)
  have hsum : ∑ I : Finset (Fin k), actE (π I) v ∈ W :=
    Submodule.sum_mem _ fun I _ => hI (π I) v hv
  refine ⟨a, b, hab, ?_⟩
  convert hsum using 1
  have hact : ∀ I, actE (π I) v = ∑ t ∈ v.support, Finsupp.single (t.image (φ I)) (v t) := by
    intro I
    unfold actE
    rw [Finsupp.mapDomain_congr (g := fun t => t.image (φ I))]
    · rfl
    · intro t ht
      simp only [Finset.map_eq_image]
      refine Finset.image_congr fun x hx => ?_
      have hxA : x ∈ A := Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨t, ht, hx⟩)
      simpa using hπ I x hxA
  simp_rw [hact]
  rw [Finset.sum_comm]
  have hsA : s = univ.image a := (Finset.image_orderEmbOfFin_univ s hs).symm
  have hsel : ∀ I, s.image (φ I) = sel a b I := by
    intro I
    rw [hsA, Finset.image_image]
    unfold sel
    congr 1; funext i
    simp only [Function.comp_apply, φ, b]
    by_cases hi : i ∈ I
    · rw [if_pos (Finset.mem_image_of_mem a hi), if_pos hi]
    · rw [if_neg (fun h => hi ((ha_inj.mem_finset_image).1 h)), if_neg hi]
  rw [Finset.sum_eq_single s]
  · simp only [cog, hsel]
  · intro t ht hts
    have hct : t.card = k := supp_card (hW hv) ht
    obtain ⟨i, hi⟩ : ∃ i, a i ∉ t := by
      by_contra hcon; push Not at hcon
      apply hts
      have hsub : s ⊆ t := by
        rw [hsA]; intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        exact hcon j
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hct, hs])).symm
    refine Finset.sum_involution (fun I _ => symmDiff I {i}) ?_ ?_ (fun _ _ => Finset.mem_univ _)
      (fun I _ => symmDiff_symmDiff_cancel_right _ _)
    · intro I _
      have : t.image (φ (symmDiff I {i})) = t.image (φ I) := by
        refine Finset.image_congr fun x hx => ?_
        have hxi : x ≠ a i := fun e => hi (e ▸ hx)
        have : x ∈ (symmDiff I {i}).image a ↔ x ∈ I.image a := by
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨j, hj, rfl⟩
            refine ⟨j, ?_, rfl⟩
            have hji : j ≠ i := fun e => hxi (e ▸ rfl)
            simpa [Finset.mem_symmDiff, hji] using hj
          · rintro ⟨j, hj, rfl⟩
            refine ⟨j, ?_, rfl⟩
            have hji : j ≠ i := fun e => hxi (e ▸ rfl)
            simp [Finset.mem_symmDiff, hji, hj]
        simp only [φ, this]
      rw [this]; exact two_M _
    · intro I _ _ h
      have : ({i} : Finset (Fin k)) = ⊥ := symmDiff_eq_left.1 h
      simp at this
  · intro hs'
    rw [Finsupp.notMem_support_iff.1 hs']
    simp [cog]

lemma cog_mem {k : ℕ} {W : Submodule (ZMod 2) (Finset ℚ →₀ E)} (hW : W ≤ XE E k) (hI : Inv W)
    {c : E} (hc : c ∈ Lsp W) {a b : Fin k → ℚ} (h : Inter a b) : cog a b c ∈ W := by
  classical
  unfold Lsp at hc
  refine Submodule.iSup_induction _ (motive := fun c => cog a b c ∈ W) hc ?_ ?_ ?_
  · intro s x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    simp only [Finsupp.lapply_apply]
    by_cases hs : s.card = k
    · obtain ⟨a0, b0, h0, hm⟩ := cog_fresh_mem hW hI hv s hs
      obtain ⟨g, hga, hgb⟩ := inter_orbit h0 h
      have := hI g _ hm
      rw [actE_cog] at this
      have e1 : (fun i => g (a0 i)) = a := funext hga
      have e2 : (fun i => g (b0 i)) = b := funext hgb
      rwa [e1, e2] at this
    · have : v s = 0 := by
        by_contra hne
        exact hs (supp_card (hW hv) (Finsupp.mem_support_iff.2 hne))
      rw [this, cog_zero]; exact W.zero_mem
  · rw [cog_zero]; exact W.zero_mem
  · intro x y hx hy; rw [cog_add]; exact W.add_mem hx hy

def rank (t : Finset ℚ) (x : ℚ) : ℕ := (t.filter (· < x)).card

def pv {k : ℕ} (r : ℕ) (c : E) : Fin k → E := fun j => if (j : ℕ) = r then c else 0

noncomputable def pvL (k r : ℕ) : E →ₗ[ZMod 2] (Fin k → E) :=
  LinearMap.pi (fun j : Fin k => if (j : ℕ) = r then LinearMap.id else 0)

lemma pvL_apply (k r : ℕ) (c : E) : pvL k r c = pv (k := k) r c := by
  funext j; simp only [pvL, pv, LinearMap.pi_apply]; split_ifs <;> simp

noncomputable def delL (E : Type) [AddCommGroup E] [Module (ZMod 2) E] (k : ℕ) : (Finset ℚ →₀ E) →ₗ[ZMod 2] (Finset ℚ →₀ (Fin k → E)) :=
  Finsupp.lsum (ZMod 2) (fun t => ∑ x ∈ t, (Finsupp.lsingle (t.erase x)) ∘ₗ pvL k (rank t x))

lemma delL_single (k : ℕ) (t : Finset ℚ) (c : E) :
    delL E k (Finsupp.single t c) = ∑ x ∈ t, Finsupp.single (t.erase x) (pv (k := k) (rank t x) c) := by
  simp [delL, Finsupp.lsum_single, pvL_apply]

lemma delL_eq (k : ℕ) (w : Finset ℚ →₀ E) :
    delL E k w = ∑ t ∈ w.support, ∑ x ∈ t, Finsupp.single (t.erase x) (pv (k := k) (rank t x) (w t)) := by
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum, map_sum]
  simp only [delL_single]

lemma actE_add (g : ℚ ≃o ℚ) (f h : Finset ℚ →₀ E) : actE g (f + h) = actE g f + actE g h := by
  simp [actE, Finsupp.mapDomain_add]

lemma actE_zero (g : ℚ ≃o ℚ) : actE g (0 : Finset ℚ →₀ E) = 0 := by simp [actE]

lemma rank_map (e : ℚ ↪ ℚ) (he : ∀ y z, e y < e z ↔ y < z) (t : Finset ℚ) (x : ℚ) :
    rank (t.map e) (e x) = rank t x := by
  classical
  unfold rank
  rw [Finset.filter_map, Finset.card_map]
  congr 2
  funext y
  simp [he]

lemma delL_act (k : ℕ) (g : ℚ ≃o ℚ) (f : Finset ℚ →₀ E) :
    delL E k (actE g f) = actE g (delL E k f) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp [actE_zero]
  | add f h hf hh => rw [actE_add, map_add, hf, hh, map_add, actE_add]
  | single t c =>
    rw [actE_single, delL_single, delL_single, actE_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [actE_single, rank_map _ (fun y z => g.lt_iff_lt), ← Finset.map_erase]

lemma delL_mem (n : ℕ) {w : Finset ℚ →₀ E} (hw : w ∈ XE E (n + 1)) :
    delL E (n + 1) w ∈ XE (Fin (n + 1) → E) n := by
  classical
  rw [delL_eq]
  refine Submodule.sum_mem _ fun t ht => Submodule.sum_mem _ fun x hx => ?_
  refine Finsupp.single_mem_supported _ _ ?_
  have := supp_card hw ht
  simp only [Set.mem_ofPred_eq]
  rw [Finset.card_erase_of_mem hx, this]; rfl

/-- position function of a cog term -/
def sf {k : ℕ} (a b : Fin k → ℚ) (I : Finset (Fin k)) (i : Fin k) : ℚ := if i ∈ I then b i else a i

lemma sf_strictMono {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) (I : Finset (Fin k)) :
    StrictMono (sf a b I) := by
  intro i j hij
  unfold sf
  split_ifs
  · exact h.bb hij
  · exact h.2 i j hij
  · exact h.ab hij.le
  · exact h.aa hij

lemma rank_strictMono {k : ℕ} {f : Fin k → ℚ} (hf : StrictMono f) (j : Fin k) :
    rank (univ.image f) (f j) = j := by
  classical
  unfold rank
  have : (univ.image f).filter (· < f j) = (Finset.Iio j).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hf.lt_iff_lt.1 hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hf hi⟩
  rw [this, Finset.card_image_of_injective _ hf.injective, Fin.card_Iio]

lemma sel_eq {k : ℕ} (a b : Fin k → ℚ) (I : Finset (Fin k)) : sel a b I = univ.image (sf a b I) := rfl

lemma sel_card {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) (I : Finset (Fin k)) :
    (sel a b I).card = k := by
  rw [sel_eq, Finset.card_image_of_injective _ (sf_strictMono h I).injective]; simp

lemma cog_mem_XE {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) (c : E) : cog a b c ∈ XE E k := by
  unfold cog
  refine Submodule.sum_mem _ fun I _ => Finsupp.single_mem_supported _ _ ?_
  simp only [Set.mem_ofPred_eq]; exact sel_card h I

lemma delL_cog {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) (c : E) : delL E k (cog a b c) = 0 := by
  classical
  unfold cog
  rw [map_sum]
  simp only [delL_single]
  have e : ∀ I : Finset (Fin k), ∑ x ∈ sel a b I, Finsupp.single ((sel a b I).erase x)
      (pv (k := k) (rank (sel a b I) x) c) =
      ∑ j : Fin k, Finsupp.single ((sel a b I).erase (sf a b I j)) (pv (k := k) j c) := by
    intro I
    rw [sel_eq, Finset.sum_image (fun i _ j _ e => (sf_strictMono h I).injective e)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rank_strictMono (sf_strictMono h I)]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  refine Finset.sum_involution (fun I _ => symmDiff I {j}) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun I _ => symmDiff_symmDiff_cancel_right _ _)
  · intro I _
    have : (sel a b (symmDiff I {j})).erase (sf a b (symmDiff I {j}) j) =
        (sel a b I).erase (sf a b I j) := by
      rw [sel_eq, sel_eq, ← Finset.image_erase (sf_strictMono h _).injective,
        ← Finset.image_erase (sf_strictMono h _).injective]
      refine Finset.image_congr fun i hi => ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      by_cases hI : i ∈ I <;> simp [sf, Finset.mem_symmDiff, hij, hI]
    rw [this]; exact two_M _
  · intro I _ _ hI
    have : ({j} : Finset (Fin k)) = ⊥ := symmDiff_eq_left.1 hI
    simp at this

noncomputable def Csp (k : ℕ) (L : Submodule (ZMod 2) E) : Submodule (ZMod 2) (Finset ℚ →₀ E) :=
  Submodule.span (ZMod 2) {f | ∃ a b : Fin k → ℚ, ∃ c ∈ L, Inter a b ∧ f = cog a b c}

lemma colex_sel {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) {I : Finset (Fin k)} (hI : I.Nonempty) :
    toColex (univ.image a) < toColex (sel a b I) := by
  rw [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  have hm := I.max'_mem hI
  refine ⟨b (I.max' hI), ?_, ?_, ?_⟩
  · rw [sel_eq]; exact Finset.mem_image.2 ⟨I.max' hI, Finset.mem_univ _, by simp [sf, hm]⟩
  · intro hb
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hb
    exact h.ab_ne j _ hj
  · intro y hy hy'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    by_cases hj : j ∈ I
    · exact h.ab (I.le_max' j hj)
    · exfalso; apply hy'
      rw [sel_eq]; exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, by simp [sf, hj]⟩

lemma sel_empty {k : ℕ} (a b : Fin k → ℚ) : sel a b ∅ = univ.image a := by
  simp [sel]

lemma cog_apply_self {k : ℕ} {a b : Fin k → ℚ} (h : Inter a b) (c : E) :
    cog a b c (univ.image a) = c := by
  classical
  unfold cog
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single ∅]
  · rw [sel_empty, Finsupp.single_eq_same]
  · intro I _ hI
    rw [Finsupp.single_eq_of_ne]
    exact (colex_sel h (Finset.nonempty_iff_ne_empty.2 hI)).ne
  · intro hh; exact absurd (Finset.mem_univ _) hh

lemma cog_apply_ne {k : ℕ} (a b : Fin k → ℚ) (c : E) (t : Finset ℚ) (ht : cog a b c t ≠ 0) :
    ∃ I, sel a b I = t := by
  classical
  by_contra hcon
  push Not at hcon
  apply ht
  unfold cog
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun I _ => Finsupp.single_eq_of_ne (hcon I).symm

lemma cog_apply_mem {k : ℕ} (a b : Fin k → ℚ) {L : Submodule (ZMod 2) E} {c : E} (hc : c ∈ L)
    (t : Finset ℚ) : cog a b c t ∈ L := by
  classical
  unfold cog
  rw [Finsupp.finsetSum_apply]
  refine L.sum_mem fun I _ => ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact hc
  · exact L.zero_mem

lemma rank_ge {k : ℕ} {a : Fin k → ℚ} (ha : StrictMono a) {t : Finset ℚ} {x : ℚ} {i j : Fin k}
    (hij : i < j) (hsub : ∀ l, (l < i ∨ l = j) → a l ∈ t ∧ a l < x) : (i : ℕ) + 1 ≤ rank t x := by
  classical
  unfold rank
  have hnot : a j ∉ (Finset.Iio i).image a := by
    intro hh
    obtain ⟨l, hl, e⟩ := Finset.mem_image.1 hh
    rw [ha.injective e] at hl
    exact absurd (Finset.mem_Iio.1 hl) (not_lt.2 hij.le)
  have hc : (insert (a j) ((Finset.Iio i).image a)).card = i + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ ha.injective, Fin.card_Iio]
  rw [← hc]
  refine Finset.card_le_card fun y hy => ?_
  rw [Finset.mem_filter]
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hsub j (Or.inr rfl)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    exact hsub l (Or.inl (Finset.mem_Iio.1 hl))

lemma delL_apply (k : ℕ) (w : Finset ℚ →₀ E) (S : Finset ℚ) (i : Fin k) :
    delL E k w S i = ∑ t ∈ w.support, ∑ x ∈ t,
      (if t.erase x = S then (if (i : ℕ) = rank t x then w t else 0) else 0) := by
  classical
  rw [delL_eq, Finsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp_all [pv]


lemma key_b (n : ℕ) {w : Finset ℚ →₀ E} {A : Finset ℚ}
    (hs : ∀ t ∈ w.support, t ⊆ A ∧ t.card = n + 1) (hd : delL E (n + 1) w = 0)
    {α : Finset ℚ} (hα : α ∈ w.support) (hmin : ∀ t ∈ w.support, toColex α ≤ toColex t)
    (hαc : α.card = n + 1) (i : Fin (n + 1)) :
    ∃ x ∈ A, α.orderEmbOfFin hαc i < x ∧ ∀ j, i < j → x < α.orderEmbOfFin hαc j := by
  classical
  set a : Fin (n + 1) → ℚ := fun i => α.orderEmbOfFin hαc i with ha_def
  have ha : StrictMono a := (α.orderEmbOfFin hαc).strictMono
  have hαa : α = univ.image a := (Finset.image_orderEmbOfFin_univ α hαc).symm
  have hai : a i ∈ α := by rw [hαa]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have haα : ∀ l, a l ∈ α := fun l => by rw [hαa]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  by_contra hcon
  push Not at hcon
  have hval := delL_apply (n + 1) w (α.erase (a i)) i
  rw [hd] at hval
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single α] at hval
  · rw [Finset.sum_eq_single (a i)] at hval
    · rw [if_pos rfl, if_pos] at hval
      · exact (Finsupp.mem_support_iff.1 hα) hval.symm
      · have := rank_strictMono ha i
        rw [← hαa] at this; exact this.symm
    · intro x hx hxi
      rw [if_neg]
      intro e
      apply hxi
      have : x ∉ α.erase x := Finset.notMem_erase x α
      rw [e] at this
      by_contra hne
      exact this (Finset.mem_erase.2 ⟨hne, hx⟩)
    · intro h; exact absurd hai h
  · intro t ht htα
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases e : t.erase x = α.erase (a i)
    · rw [if_pos e]
      by_cases er : (i : ℕ) = rank t x
      · exfalso
        have htins : t = insert x (α.erase (a i)) := by rw [← e, Finset.insert_erase hx]
        have hxS : x ∉ α.erase (a i) := by rw [← e]; exact Finset.notMem_erase x t
        have hxai : x ≠ a i := by
          intro hxa; apply htα; rw [htins, hxa, Finset.insert_erase hai]
        have hait : a i ∉ t := by
          rw [htins, Finset.mem_insert]; push Not
          exact ⟨hxai.symm, Finset.notMem_erase _ _⟩
        obtain ⟨z, hzt, hzα, hz⟩ := (Finset.Colex.toColex_le_toColex.1 (hmin t ht)) hai hait
        have hzx : z = x := by
          rw [htins, Finset.mem_insert] at hzt
          rcases hzt with h | h
          · exact h
          · exact absurd (Finset.mem_of_mem_erase h) hzα
        rw [hzx] at hz
        have hlt : a i < x := lt_of_le_of_ne hz (Ne.symm hxai)
        have hxA : x ∈ A := (hs t ht).1 hx
        obtain ⟨j, hij, hjx⟩ := hcon x hxA hlt
        have hjS : a j ∈ α.erase (a i) := Finset.mem_erase.2 ⟨fun h => hij.ne' (ha.injective h), haα j⟩
        have hjx' : a j < x := lt_of_le_of_ne hjx (fun h => hxS (h ▸ hjS))
        have := rank_ge ha (t := t) (x := x) hij (fun l hl => by
          rcases hl with hl | rfl
          · refine ⟨?_, (ha hl).trans hlt⟩
            rw [htins]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hl.ne (ha.injective h), haα l⟩)
          · exact ⟨by rw [htins]; exact Finset.mem_insert_of_mem hjS, hjx'⟩)
        omega
      · rw [if_neg er]
    · rw [if_neg e]
  · intro h; exact absurd hα h

lemma K2 (n : ℕ) (A : Finset ℚ) (L : Submodule (ZMod 2) E) : ∀ N : ℕ, ∀ w : Finset ℚ →₀ E,
    (∀ t ∈ w.support, t ⊆ A ∧ t.card = n + 1) → delL E (n + 1) w = 0 → (∀ t, w t ∈ L) →
    (A.powersetCard (n + 1)).card ≤
      ((A.powersetCard (n + 1)).filter (fun u => ∀ t ∈ w.support, toColex u < toColex t)).card + N →
    w ∈ Csp (n + 1) L := by
  classical
  intro N
  induction N with
  | zero =>
    intro w hs hd hL hc
    by_cases hw : w = 0
    · rw [hw]; exact Submodule.zero_mem _
    exfalso
    obtain ⟨α, hα⟩ := Finsupp.support_nonempty_iff.2 hw
    have hαP : α ∈ A.powersetCard (n + 1) := Finset.mem_powersetCard.2 (hs α hα)
    have hlt : ((A.powersetCard (n + 1)).filter (fun u => ∀ t ∈ w.support, toColex u < toColex t)).card
        < (A.powersetCard (n + 1)).card := by
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
      have := (Finset.mem_filter.1 (hsub hαP)).2 α hα
      exact lt_irrefl _ this
    omega
  | succ N ih =>
    intro w hs hd hL hc
    by_cases hw : w = 0
    · rw [hw]; exact Submodule.zero_mem _
    obtain ⟨α, hα, hmin⟩ := w.support.exists_min_image toColex (Finsupp.support_nonempty_iff.2 hw)
    obtain ⟨hαA, hαc⟩ := hs α hα
    set a : Fin (n + 1) → ℚ := fun i => α.orderEmbOfFin hαc i with ha_def
    have hαa : α = univ.image a := (Finset.image_orderEmbOfFin_univ α hαc).symm
    have haα : ∀ l, a l ∈ α := fun l => by rw [hαa]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have key := key_b n hs hd hα hmin hαc
    choose b hbA hb1 hb2 using key
    have hab : Inter a b := ⟨hb1, fun i j hij => hb2 i j hij⟩
    set w' := w - cog a b (w α) with hw'
    have hw'α : w' α = 0 := by
      rw [hw', Finsupp.sub_apply, hαa, cog_apply_self hab, ← hαa, sub_self]
    have hsupp : ∀ t ∈ w'.support, t ⊆ A ∧ t.card = n + 1 ∧ toColex α < toColex t := by
      intro t ht
      have htα : t ≠ α := by rintro rfl; exact (Finsupp.mem_support_iff.1 ht) hw'α
      by_cases hwt : w t = 0
      · have hct : cog a b (w α) t ≠ 0 := by
          intro h0; apply Finsupp.mem_support_iff.1 ht
          rw [hw', Finsupp.sub_apply, hwt, h0, sub_zero]
        obtain ⟨I, rfl⟩ := cog_apply_ne a b (w α) t hct
        rcases I.eq_empty_or_nonempty with rfl | hI
        · exact absurd (by rw [sel_empty, ← hαa]) htα
        refine ⟨?_, sel_card hab I, ?_⟩
        · intro y hy
          rw [sel_eq] at hy
          obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hy
          unfold sf; split_ifs
          · exact hbA l
          · exact hαA (haα l)
        · have := colex_sel hab hI; rwa [← hαa] at this
      · have ht' : t ∈ w.support := Finsupp.mem_support_iff.2 hwt
        refine ⟨(hs t ht').1, (hs t ht').2, lt_of_le_of_ne (hmin t ht') ?_⟩
        intro e; exact htα (toColex_inj.1 e).symm
    have hrec : w' ∈ Csp (n + 1) L := by
      refine ih w' (fun t ht => ⟨(hsupp t ht).1, (hsupp t ht).2.1⟩) ?_ ?_ ?_
      · rw [hw', map_sub, hd, delL_cog hab, sub_self]
      · intro t; rw [hw', Finsupp.sub_apply]; exact L.sub_mem (hL t) (cog_apply_mem a b (hL α) t)
      · have hsub : insert α ((A.powersetCard (n + 1)).filter
            (fun u => ∀ t ∈ w.support, toColex u < toColex t)) ⊆
            (A.powersetCard (n + 1)).filter (fun u => ∀ t ∈ w'.support, toColex u < toColex t) := by
          intro u hu
          rcases Finset.mem_insert.1 hu with rfl | hu
          · exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hαA, hαc⟩,
              fun t ht => (hsupp t ht).2.2⟩
          · obtain ⟨huP, hu⟩ := Finset.mem_filter.1 hu
            exact Finset.mem_filter.2 ⟨huP, fun t ht => (hu α hα).trans (hsupp t ht).2.2⟩
        have hnot : α ∉ (A.powersetCard (n + 1)).filter
            (fun u => ∀ t ∈ w.support, toColex u < toColex t) := by
          intro hh; exact lt_irrefl _ ((Finset.mem_filter.1 hh).2 α hα)
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at this
        omega
    have hweq : w = w' + cog a b (w α) := by rw [hw', sub_add_cancel]
    rw [hweq]
    exact Submodule.add_mem _ hrec (Submodule.subset_span ⟨a, b, w α, hL α, hab, rfl⟩)


lemma inj_step (n : ℕ) {W1 W2 : Submodule (ZMod 2) (Finset ℚ →₀ E)}
    (h1 : W1 ≤ XE E (n + 1)) (h2 : W2 ≤ XE E (n + 1)) (i2 : Inv W2)
    (hL : Lsp W1 = Lsp W2) (hD : W1.map (delL E (n + 1)) = W2.map (delL E (n + 1))) : W1 ≤ W2 := by
  classical
  intro w hw
  have : delL E (n + 1) w ∈ W2.map (delL E (n + 1)) := hD ▸ Submodule.mem_map_of_mem hw
  obtain ⟨w', hw', he⟩ := Submodule.mem_map.1 this
  set d := w - w' with hd
  have hdC : d ∈ Csp (n + 1) (Lsp W2) := by
    refine K2 n (d.support.biUnion id) (Lsp W2) ((d.support.biUnion id).powersetCard (n + 1)).card d ?_ ?_ ?_ (by omega)
    · intro t ht
      refine ⟨fun x hx => Finset.mem_biUnion.2 ⟨t, ht, hx⟩, ?_⟩
      exact supp_card (Submodule.sub_mem _ (h1 hw) (h2 hw')) ht
    · rw [hd, map_sub, he, sub_self]
    · intro t
      rw [hd, Finsupp.sub_apply]
      refine Submodule.sub_mem _ ?_ ?_
      · rw [← hL]; exact Submodule.mem_iSup_of_mem t (Submodule.mem_map_of_mem hw)
      · exact Submodule.mem_iSup_of_mem t (Submodule.mem_map_of_mem hw')
  have hCW : Csp (n + 1) (Lsp W2) ≤ W2 := by
    refine Submodule.span_le.2 ?_
    rintro f ⟨a, b, c, hc, hab, rfl⟩
    exact cog_mem h2 i2 hc hab
  have : w = w' + d := by rw [hd, add_sub_cancel]
  rw [this]
  exact W2.add_mem hw' (hCW hdC)

lemma finite_submodules (M : Type) [AddCommGroup M] [Module (ZMod 2) M] [Finite M] :
    (Set.univ : Set (Submodule (ZMod 2) M)).Finite := by
  have : Finite (Submodule (ZMod 2) M) :=
    Finite.of_injective (fun W : Submodule (ZMod 2) M => (W : Set M)) SetLike.coe_injective
  exact Set.finite_univ

theorem gen (k : ℕ) : ∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [Finite E],
    {W : Submodule (ZMod 2) (Finset ℚ →₀ E) | W ≤ XE E k ∧ Inv W}.Finite := by
  classical
  induction k with
  | zero =>
    intro E _ _ _
    refine Set.Finite.of_finite_image (f := fun W => W.map (Finsupp.lapply (R := ZMod 2) (M := E) ∅))
      ((finite_submodules E).subset (Set.subset_univ _)) ?_
    have key : ∀ W1 W2 : Submodule (ZMod 2) (Finset ℚ →₀ E), W2 ≤ XE E 0 →
        W1.map (Finsupp.lapply (R := ZMod 2) (M := E) ∅) = W2.map (Finsupp.lapply ∅) → W1 ≤ XE E 0 →
        W1 ≤ W2 := by
      intro W1 W2 h2 he h1 w hw
      have : w ∅ ∈ W2.map (Finsupp.lapply (R := ZMod 2) (M := E) ∅) :=
        he ▸ Submodule.mem_map_of_mem (f := Finsupp.lapply ∅) hw
      obtain ⟨w', hw', e⟩ := Submodule.mem_map.1 this
      have : w' = w := by
        ext t
        by_cases ht : t = ∅
        · subst ht; exact e
        · have z1 : w t = 0 := by
            by_contra hne
            exact ht (Finset.card_eq_zero.1 (supp_card (h1 hw) (Finsupp.mem_support_iff.2 hne)))
          have z2 : w' t = 0 := by
            by_contra hne
            exact ht (Finset.card_eq_zero.1 (supp_card (h2 hw') (Finsupp.mem_support_iff.2 hne)))
          rw [z1, z2]
      rw [← this]; exact hw'
    intro W1 hW1 W2 hW2 he
    exact le_antisymm (key W1 W2 hW2.1 he hW1.1) (key W2 W1 hW1.1 he.symm hW2.1)
  | succ n ih =>
    intro E _ _ _
    have IH := ih (Fin (n + 1) → E)
    refine Set.Finite.of_finite_image (f := fun W => (Lsp W, W.map (delL E (n + 1))))
      (((finite_submodules E).prod IH).subset ?_) ?_
    · rintro _ ⟨W, ⟨hW, hI⟩, rfl⟩
      refine ⟨Set.mem_univ _, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact delL_mem n (hW hw)
      · intro g f hf
        obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hf
        rw [← delL_act]
        exact Submodule.mem_map_of_mem (hI g w hw)
    · intro W1 hW1 W2 hW2 he
      simp only [Prod.mk.injEq] at he
      exact le_antisymm (inj_step n hW1.1 hW2.1 hW2.2 he.1 he.2)
        (inj_step n hW2.1 hW1.1 hW1.2 he.1.symm he.2.symm)

end OMA.Aux428659

theorem OMA.solution : type_of% @OMA.S_mo_428659.main := by
  intro k
  exact OMA.Aux428659.gen k (ZMod 2)
