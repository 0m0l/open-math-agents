import OMAReductions.R_sync_aperiodic_strong_n_1_R1
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-!
# Proof of sync-aperiodic-strong-n-1.R1.H1 (Trahtman's Stable Partial Order Theorem)

Proves `OMA.R_sync_aperiodic_strong_n_1_R1.H1`: every strongly connected aperiodic
automaton with at least two states admits a nontrivial partial order preserved by
every transition letter.

Proof outline:
1. Form the reachability preorder on off-diagonal pairs `Off = {(p, q) | p ≠ q}`
   and select a pair `e0 = (p0, q0) ∈ Off` minimizing its reachable off-diagonal cone `R`.
   Then `R` is a nonempty sink strongly connected component of `Off`.
2. Among all words fixing both `p0` and `q0`, choose `w0` minimizing the image size.
   By aperiodicity of `w0`, repeating `w0` gives a word `wf` whose action `f` is idempotent,
   fixes `p0` and `q0`, and has minimum image `S = im(f)` among words fixing `p0` and `q0`.
3. For any `e' = (a, b) ∈ R ∩ S²`, take words `u, v` carrying `e0 ↦ e' ↦ e0`.
   Then `wf ++ u ++ wf ++ v ++ wf` fixes `p0, q0` with image inside `S`, hence equal to `S`.
   Thus `g = (act δ (u ++ wf))|_S` is a bijection on `S`, and aperiodicity forces `g = id_S`,
   yielding `a = p0` and `b = q0`. Hence `R ∩ S² = {e0}`.
4. Any directed cycle in `R` can be mapped by a word sending its first edge to `e0`,
   followed by `wf`, into a closed walk inside `S` whose non-loop edges can only be `(p0, q0)`,
   which is impossible since `p0 ≠ q0`.
5. Therefore the reflexive-transitive closure of `R` is a nontrivial stable partial order.
-/

namespace ProofAperiodicR1H1

private theorem act_append {n k : ℕ} (δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k)
    (u v : List (Fin k)) (q : Fin n) :
    OMA.S_sync_aperiodic_strong_n_1.act δ (u ++ v) q =
      OMA.S_sync_aperiodic_strong_n_1.act δ v
        (OMA.S_sync_aperiodic_strong_n_1.act δ u q) := by
  simp [OMA.S_sync_aperiodic_strong_n_1.act]

private theorem word_pow_act {n k : ℕ} (δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k)
    (w : List (Fin k)) (m : ℕ) :
    ∃ u : List (Fin k), ∀ q : Fin n,
      OMA.S_sync_aperiodic_strong_n_1.act δ u q =
        (OMA.S_sync_aperiodic_strong_n_1.act δ w)^[m] q := by
  induction m with
  | zero => exact ⟨[], fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u ++ w, ?_⟩
    intro q
    rw [act_append, hu q, Function.iterate_succ_apply']

private theorem iterate_stable_add {α : Type} {f : α → α} {s : ℕ}
    (hs : f^[s] = f^[s + 1]) (j : ℕ) : f^[s + j] = f^[s] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : f^[s + (j + 1)] = f^[s + 1 + j] := by
      rw [show s + (j + 1) = s + 1 + j by omega]
    rw [h1, Function.iterate_add, ← hs, ← Function.iterate_add]
    exact ih

private theorem iterate_stable_ge {α : Type} {f : α → α} {s t : ℕ}
    (hs : f^[s] = f^[s + 1]) (ht : s ≤ t) : f^[t] = f^[s] := by
  rw [show t = s + (t - s) by omega]
  exact iterate_stable_add hs (t - s)

private theorem aperiodic_inj_eq_id {α : Type} {f : α → α} {s : ℕ}
    (hs : f^[s] = f^[s + 1]) (hinj : Function.Injective f) (x : α) : f x = x := by
  have h1 : f^[s] (f x) = f^[s] x := by
    have h := congrFun hs x
    rw [Function.iterate_succ_apply] at h
    exact h.symm
  exact hinj.iterate s h1

private theorem trahtman_order : OMA.R_sync_aperiodic_strong_n_1_R1.H1 := by
  intro n k δ hn2 _hstrong haper
  classical
  let Off : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hOffNe : Off.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  let Reach : (Fin n × Fin n) → (Fin n × Fin n) → Prop := fun e1 e2 =>
    ∃ w : List (Fin k),
      OMA.S_sync_aperiodic_strong_n_1.act δ w e1.1 = e2.1 ∧
      OMA.S_sync_aperiodic_strong_n_1.act δ w e1.2 = e2.2
  have hReachRefl : ∀ e, Reach e e := fun _ => ⟨[], rfl, rfl⟩
  have hReachTrans : ∀ e1 e2 e3, Reach e1 e2 → Reach e2 e3 → Reach e1 e3 := by
    intro e1 e2 e3 ⟨w1, h1a, h1b⟩ ⟨w2, h2a, h2b⟩
    exact ⟨w1 ++ w2, by rw [act_append, h1a, h2a], by rw [act_append, h1b, h2b]⟩
  let Cone : (Fin n × Fin n) → Finset (Fin n × Fin n) :=
    fun e => Off.filter (fun e' => Reach e e')
  obtain ⟨e0, he0Off, he0Min⟩ := Finset.exists_min_image Off (fun e => (Cone e).card) hOffNe
  let R : Finset (Fin n × Fin n) := Cone e0
  have he0R : e0 ∈ R := Finset.mem_filter.mpr ⟨he0Off, hReachRefl e0⟩
  have hRoff : ∀ e ∈ R, e.1 ≠ e.2 :=
    fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hRsink : ∀ e ∈ R, ∀ e', e'.1 ≠ e'.2 → Reach e e' → e' ∈ R := by
    intro e he e' hne hre
    have he'Off : e' ∈ Off := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact Finset.mem_filter.mpr ⟨he'Off, hReachTrans e0 e e' (Finset.mem_filter.mp he).2 hre⟩
  have hRscc : ∀ e1 ∈ R, ∀ e2 ∈ R, Reach e1 e2 := by
    intro e1 he1 e2 he2
    have hsub : Cone e1 ⊆ Cone e0 := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        hReachTrans e0 e1 x (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp hx).2⟩
    have hcard : (Cone e0).card ≤ (Cone e1).card := he0Min e1 (Finset.mem_filter.mp he1).1
    have heq : Cone e1 = Cone e0 := Finset.eq_of_subset_of_card_le hsub hcard
    have he2C1 : e2 ∈ Cone e1 := heq.symm ▸ he2
    exact (Finset.mem_filter.mp he2C1).2
  -- Choose a word fixing e0.1 and e0.2 of minimum image cardinality.
  let p0 : Fin n := e0.1
  let q0 : Fin n := e0.2
  have hp0q0 : p0 ≠ q0 := hRoff e0 he0R
  let FixImgs : Finset (Finset (Fin n)) := Finset.univ.filter (fun T =>
    ∃ w : List (Fin k),
      OMA.S_sync_aperiodic_strong_n_1.act δ w p0 = p0 ∧
      OMA.S_sync_aperiodic_strong_n_1.act δ w q0 = q0 ∧
      Finset.univ.image (OMA.S_sync_aperiodic_strong_n_1.act δ w) = T)
  have hFixNe : FixImgs.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], rfl, rfl, ?_⟩⟩
    ext x
    simp [OMA.S_sync_aperiodic_strong_n_1.act]
  obtain ⟨S0, hS0Mem, hS0Min⟩ := Finset.exists_min_image FixImgs Finset.card hFixNe
  obtain ⟨w0, hw0p, hw0q, hw0Img⟩ := (Finset.mem_filter.mp hS0Mem).2
  -- Take an idempotent positive power wf of w0.
  obtain ⟨m, hm⟩ := haper w0
  obtain ⟨wf, hwf⟩ := word_pow_act δ w0 (m + 1)
  let f : Fin n → Fin n := OMA.S_sync_aperiodic_strong_n_1.act δ wf
  have hf_eq : ∀ x, f x = (OMA.S_sync_aperiodic_strong_n_1.act δ w0)^[m + 1] x := hwf
  have hf_idem : ∀ x, f (f x) = f x := by
    intro x
    rw [hf_eq, hf_eq, ← Function.iterate_add_apply]
    have h1 := congrFun (iterate_stable_ge hm (by omega : m ≤ (m + 1) + (m + 1))) x
    have h2 := congrFun (iterate_stable_ge hm (by omega : m ≤ m + 1)) x
    exact h1.trans h2.symm
  have hfp0 : f p0 = p0 := by
    rw [hf_eq]
    have hfix : ∀ t : ℕ, (OMA.S_sync_aperiodic_strong_n_1.act δ w0)^[t] p0 = p0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih, hw0p]
    exact hfix (m + 1)
  have hfq0 : f q0 = q0 := by
    rw [hf_eq]
    have hfix : ∀ t : ℕ, (OMA.S_sync_aperiodic_strong_n_1.act δ w0)^[t] q0 = q0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih, hw0q]
    exact hfix (m + 1)
  let S : Finset (Fin n) := Finset.univ.image f
  have hS_fix : ∀ x ∈ S, f x = x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact hf_idem y
  have hp0S : p0 ∈ S := Finset.mem_image.mpr ⟨p0, Finset.mem_univ p0, hfp0⟩
  have hq0S : q0 ∈ S := Finset.mem_image.mpr ⟨q0, Finset.mem_univ q0, hfq0⟩
  have hS_min : ∀ w : List (Fin k),
      OMA.S_sync_aperiodic_strong_n_1.act δ w p0 = p0 →
      OMA.S_sync_aperiodic_strong_n_1.act δ w q0 = q0 →
      S.card ≤ (Finset.univ.image (OMA.S_sync_aperiodic_strong_n_1.act δ w)).card := by
    intro w hwp hwq
    have hsub : S ⊆ S0 := by
      rw [← hw0Img]
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hf_eq, Function.iterate_succ_apply']
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hmem : Finset.univ.image (OMA.S_sync_aperiodic_strong_n_1.act δ w) ∈ FixImgs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwp, hwq, rfl⟩
    exact le_trans (Finset.card_le_card hsub) (hS0Min _ hmem)
  -- Key claim: R ∩ S² = {e0}.
  have hUnique : ∀ a b : Fin n, (a, b) ∈ R → a ∈ S → b ∈ S → a = p0 ∧ b = q0 := by
    intro a b habR haS hbS
    obtain ⟨u, hup, huq⟩ := hRscc e0 he0R (a, b) habR
    obtain ⟨v, hva, hvb⟩ := hRscc (a, b) habR e0 he0R
    let W : List (Fin k) := wf ++ u ++ wf ++ v ++ wf
    have hWp : OMA.S_sync_aperiodic_strong_n_1.act δ W p0 = p0 := by
      simp only [W, act_append]
      change f (OMA.S_sync_aperiodic_strong_n_1.act δ v
        (f (OMA.S_sync_aperiodic_strong_n_1.act δ u (f p0)))) = p0
      rw [hfp0, hup, hS_fix a haS, hva, hfp0]
    have hWq : OMA.S_sync_aperiodic_strong_n_1.act δ W q0 = q0 := by
      simp only [W, act_append]
      change f (OMA.S_sync_aperiodic_strong_n_1.act δ v
        (f (OMA.S_sync_aperiodic_strong_n_1.act δ u (f q0)))) = q0
      rw [hfq0, huq, hS_fix b hbS, hvb, hfq0]
    have hWsub : Finset.univ.image (OMA.S_sync_aperiodic_strong_n_1.act δ W) ⊆ S := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [W, act_append]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hWeq : Finset.univ.image (OMA.S_sync_aperiodic_strong_n_1.act δ W) = S :=
      Finset.eq_of_subset_of_card_le hWsub (hS_min W hWp hWq)
    -- Define g : S → S by act δ (u ++ wf) restricted to S, and h : S → S by act δ (v ++ wf).
    let g : {x : Fin n // x ∈ S} → {x : Fin n // x ∈ S} := fun x =>
      ⟨OMA.S_sync_aperiodic_strong_n_1.act δ (u ++ wf) x.1, by
        rw [act_append]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
    let hmap : {x : Fin n // x ∈ S} → {x : Fin n // x ∈ S} := fun x =>
      ⟨OMA.S_sync_aperiodic_strong_n_1.act δ (v ++ wf) x.1, by
        rw [act_append]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
    have hcompSurj : Function.Surjective (fun x => hmap (g x)) := by
      intro y
      have hyImg : y.1 ∈ Finset.univ.image (OMA.S_sync_aperiodic_strong_n_1.act δ W) :=
        hWeq.symm ▸ y.2
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hyImg
      refine ⟨⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      simp only [hmap, g, act_append, f]
      simpa [W, act_append, f] using hx
    have hcompBij : Function.Bijective (fun x => hmap (g x)) :=
      Finite.injective_iff_surjective.mpr hcompSurj |> fun hinj => ⟨hinj, hcompSurj⟩
    have hgInj : Function.Injective g := by
      intro x1 x2 hgx
      exact hcompBij.1 (congrArg hmap hgx)
    obtain ⟨s, hs⟩ := haper (u ++ wf)
    have hgIter : ∀ t : ℕ, ∀ x : {x : Fin n // x ∈ S},
        (g^[t] x).1 = (OMA.S_sync_aperiodic_strong_n_1.act δ (u ++ wf))^[t] x.1 := by
      intro t
      induction t with
      | zero => intro x; rfl
      | succ t ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih x]
    have hgStable : g^[s] = g^[s + 1] := by
      funext x
      apply Subtype.ext
      rw [hgIter s x, hgIter (s + 1) x, hs]
    have hgId : ∀ x : {x : Fin n // x ∈ S}, g x = x :=
      aperiodic_inj_eq_id hgStable hgInj
    have hpEq : a = p0 := by
      have h1 := congrArg Subtype.val (hgId ⟨p0, hp0S⟩)
      simp only [g, act_append] at h1
      change f (OMA.S_sync_aperiodic_strong_n_1.act δ u p0) = p0 at h1
      rw [hup, hS_fix a haS] at h1
      exact h1
    have hqEq : b = q0 := by
      have h1 := congrArg Subtype.val (hgId ⟨q0, hq0S⟩)
      simp only [g, act_append] at h1
      change f (OMA.S_sync_aperiodic_strong_n_1.act δ u q0) = q0 at h1
      rw [huq, hS_fix b hbS] at h1
      exact h1
    exact ⟨hpEq, hqEq⟩
  -- Define r as the reflexive-transitive closure of R.
  let r : Fin n → Fin n → Prop := Relation.ReflTransGen (fun x y => (x, y) ∈ R)
  have hrStab : ∀ x y a, r x y → r (δ x a) (δ y a) := by
    intro x y a hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      by_cases hdv : δ u a = δ v a
      · rw [← hdv]; exact ih
      · have hmem : (δ u a, δ v a) ∈ R :=
          hRsink (u, v) huv (δ u a, δ v a) hdv ⟨[a], rfl, rfl⟩
        exact Relation.ReflTransGen.tail ih hmem
  have hrWord : ∀ w : List (Fin k), ∀ x y : Fin n, r x y →
      r (OMA.S_sync_aperiodic_strong_n_1.act δ w x)
        (OMA.S_sync_aperiodic_strong_n_1.act δ w y) := by
    intro w
    induction w with
    | nil => intro x y h; exact h
    | cons a w ih => intro x y h; exact ih _ _ (hrStab x y a h)
  have hrAnti : ∀ x y : Fin n, r x y → r y x → x = y := by
    intro x y hxy hyx
    by_contra hne
    -- Extract a first R-step (x, z) along x ->+ y so x -> z ->* y ->* x.
    obtain ⟨z, hxzR, hzy⟩ : ∃ z : Fin n, (x, z) ∈ R ∧ r z y := by
      cases Relation.ReflTransGen.cases_head hxy with
      | inl heq => exact False.elim (hne heq)
      | inr hex => exact hex
    have hzx : r z x := hzy.trans hyx
    -- Send (x, z) to (p0, q0) via R's SCC property, then apply wf.
    obtain ⟨w, hwx, hwz⟩ := hRscc (x, z) hxzR e0 he0R
    let w' : List (Fin k) := w ++ wf
    have hstepS : ∀ u v : Fin n, (u, v) ∈ R →
        OMA.S_sync_aperiodic_strong_n_1.act δ w' u = q0 →
        OMA.S_sync_aperiodic_strong_n_1.act δ w' v = q0 := by
      intro u v huvR huq
      let u' := OMA.S_sync_aperiodic_strong_n_1.act δ w' u
      let v' := OMA.S_sync_aperiodic_strong_n_1.act δ w' v
      have hu'S : u' ∈ S := by
        simp only [u', w', act_append]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have hv'S : v' ∈ S := by
        simp only [v', w', act_append]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      by_cases heq : u' = v'
      · exact heq.symm.trans huq
      · have huv'R : (u', v') ∈ R := hRsink (u, v) huvR (u', v') heq ⟨w', rfl, rfl⟩
        have hup0 := (hUnique u' v' huv'R hu'S hv'S).1
        exact False.elim (hp0q0 (hup0.symm.trans huq))
    have hpathS : ∀ u v : Fin n, r u v →
        OMA.S_sync_aperiodic_strong_n_1.act δ w' u = q0 →
        OMA.S_sync_aperiodic_strong_n_1.act δ w' v = q0 := by
      intro u v huv huq
      induction huv with
      | refl => exact huq
      | tail _ hstep ih => exact hstepS _ _ hstep ih
    have hw'z : OMA.S_sync_aperiodic_strong_n_1.act δ w' z = q0 := by
      simp only [w', act_append, hwz]
      exact hfq0
    have hw'x : OMA.S_sync_aperiodic_strong_n_1.act δ w' x = p0 := by
      simp only [w', act_append, hwx]
      exact hfp0
    have hcontra : OMA.S_sync_aperiodic_strong_n_1.act δ w' x = q0 :=
      hpathS z x hzx hw'z
    exact hp0q0 (hw'x.symm.trans hcontra)
  exact ⟨r,
    fun _ => Relation.ReflTransGen.refl,
    hrAnti,
    fun _ _ _ h1 h2 => h1.trans h2,
    hrStab,
    p0, q0, hp0q0, Relation.ReflTransGen.single he0R⟩

end ProofAperiodicR1H1

theorem OMA.solution : OMA.R_sync_aperiodic_strong_n_1_R1.H1 := by
  exact ProofAperiodicR1H1.trahtman_order
