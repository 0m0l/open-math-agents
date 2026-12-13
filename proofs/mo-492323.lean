import OMAStatements.S_mo_492323
import Mathlib

namespace OMA.H492323

open OMA.S_mo_492323

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

lemma ch_refl (f : C(X, Y)) : CHomotopic f f :=
  ⟨Unit, inferInstance, inferInstance, (), (), f.comp ContinuousMap.snd, fun _ => rfl, fun _ => rfl⟩

lemma ch_symm {f g : C(X, Y)} (h : CHomotopic f g) : CHomotopic g f := by
  obtain ⟨Z, tZ, hZ, z0, z1, H, h0, h1⟩ := h
  exact ⟨Z, tZ, hZ, z1, z0, H, h1, h0⟩

lemma ch_comp_left {f f' : C(X, Y)} (h : CHomotopic f f') (g : C(Y, W)) :
    CHomotopic (g.comp f) (g.comp f') := by
  obtain ⟨Z, tZ, hZ, z0, z1, H, h0, h1⟩ := h
  exact ⟨Z, tZ, hZ, z0, z1, g.comp H, fun x => by simp [h0], fun x => by simp [h1]⟩

lemma ch_comp_right {f f' : C(Y, W)} (h : CHomotopic f f') (k : C(X, Y)) :
    CHomotopic (f.comp k) (f'.comp k) := by
  obtain ⟨Z, tZ, hZ, z0, z1, H, h0, h1⟩ := h
  exact ⟨Z, tZ, hZ, z0, z1, H.comp ((ContinuousMap.id Z).prodMap k),
    fun x => by simp [h0], fun x => by simp [h1]⟩

lemma ch_congr {f f' g g' : C(X, Y)} (h : CHomotopic f g) (hf : ∀ x, f x = f' x)
    (hg : ∀ x, g x = g' x) : CHomotopic f' g' := by
  have e1 : f = f' := ContinuousMap.ext hf
  have e2 : g = g' := ContinuousMap.ext hg
  subst e1 e2; exact h

lemma ch_trans {f g k : C(X, Y)} (hfg : CHomotopic f g) (hgk : CHomotopic g k) :
    CHomotopic f k := by
  classical
  obtain ⟨Z1, t1, c1, z0, z1, h1, h10, h11⟩ := hfg
  obtain ⟨Z2, t2, c2, w0, w1, h2, h20, h21⟩ := hgk
  let S : Set (Z1 × Z2) := {p | p.1 = z1 ∨ p.2 = w0}
  have hS : S = Set.range (fun z : Z1 => (z, w0)) ∪ Set.range (fun w : Z2 => (z1, w)) := by
    ext p
    simp only [S, Set.mem_setOf_eq, Set.mem_union, Set.mem_range]
    constructor
    · rintro (h | h)
      · right; exact ⟨p.2, by rw [← h]⟩
      · left; exact ⟨p.1, by rw [← h]⟩
    · rintro (⟨z, rfl⟩ | ⟨w, rfl⟩)
      · right; rfl
      · left; rfl
  have hSc : IsConnected S := by
    rw [hS]
    have r1 : IsConnected (Set.range (fun z : Z1 => (z, w0))) :=
      isConnected_range (continuous_id.prodMk continuous_const)
    have r2 : IsConnected (Set.range (fun w : Z2 => (z1, w))) :=
      isConnected_range (continuous_const.prodMk continuous_id)
    exact IsConnected.union ⟨(z1, w0), ⟨z1, rfl⟩, ⟨w0, rfl⟩⟩ r1 r2
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSc
  let F : S × X → Y := fun q => if q.1.1.2 = w0 then h1 (q.1.1.1, q.2) else h2 (q.1.1.2, q.2)
  have hgx1 : ∀ x, h1 (z1, x) = g x := h11
  have hgx2 : ∀ x, h2 (w0, x) = g x := h20
  have hF : Continuous F := by
    rw [continuous_def]
    intro V hV
    let A : Set (S × X) := {q | h1 (q.1.1.1, q.2) ∈ V}
    let B : Set (S × X) := {q | h2 (q.1.1.2, q.2) ∈ V}
    have hA : IsOpen A := hV.preimage (by fun_prop)
    have hB : IsOpen B := hV.preimage (by fun_prop)
    have hC1 : IsOpen {q : S × X | q.1.1.1 ∈ (closure {z1})ᶜ} :=
      isClosed_closure.isOpen_compl.preimage (by fun_prop)
    have hC2 : IsOpen {q : S × X | q.1.1.2 ∈ (closure {w0})ᶜ} :=
      isClosed_closure.isOpen_compl.preimage (by fun_prop)
    have key : F ⁻¹' V = (A ∩ B) ∪ (A ∩ {q : S × X | q.1.1.1 ∈ (closure {z1})ᶜ}) ∪
        (B ∩ {q : S × X | q.1.1.2 ∈ (closure {w0})ᶜ}) := by
      ext ⟨⟨⟨z, w⟩, hp⟩, x⟩
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_compl_iff, F, A, B]
      have hp' : z = z1 ∨ w = w0 := hp
      constructor
      · intro hF
        by_cases hw : w = w0
        · rw [if_pos hw] at hF
          by_cases hz : z ∈ closure {z1}
          · left; left
            refine ⟨hF, ?_⟩
            rw [hw, hgx2]
            have hm : h1 (z, x) ∈ closure {h1 (z1, x)} := by
              have := image_closure_subset_closure_image
                (f := fun z' : Z1 => h1 (z', x)) (s := {z1}) (by fun_prop)
              rw [Set.image_singleton] at this
              exact this ⟨z, hz, rfl⟩
            rw [hgx1] at hm
            obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hm V hV hF
            rw [Set.mem_singleton_iff] at hy
            rwa [hy] at hyV
          · left; right; exact ⟨hF, hz⟩
        · rw [if_neg hw] at hF
          have hz : z = z1 := hp'.resolve_right hw
          by_cases hwc : w ∈ closure {w0}
          · left; left
            refine ⟨?_, hF⟩
            rw [hz, hgx1]
            have hm : h2 (w, x) ∈ closure {h2 (w0, x)} := by
              have := image_closure_subset_closure_image
                (f := fun w' : Z2 => h2 (w', x)) (s := {w0}) (by fun_prop)
              rw [Set.image_singleton] at this
              exact this ⟨w, hwc, rfl⟩
            rw [hgx2] at hm
            obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hm V hV hF
            rw [Set.mem_singleton_iff] at hy
            rwa [hy] at hyV
          · right; exact ⟨hF, hwc⟩
      · rintro ((⟨ha, hb⟩ | ⟨ha, hz⟩) | ⟨hb, hw⟩)
        · split_ifs <;> assumption
        · have hz' : z ≠ z1 := fun h => hz (h ▸ subset_closure rfl)
          have hw : w = w0 := hp'.resolve_left hz'
          rw [if_pos hw]; exact ha
        · have hw' : w ≠ w0 := fun h => hw (h ▸ subset_closure rfl)
          rw [if_neg hw']; exact hb
    rw [key]
    exact ((hA.inter hB).union (hA.inter hC1)).union (hB.inter hC2)
  refine ⟨S, inferInstance, inferInstance, ⟨(z0, w0), Or.inr rfl⟩, ⟨(z1, w1), Or.inl rfl⟩,
    ⟨F, hF⟩, fun x => ?_, fun x => ?_⟩
  · show (if w0 = w0 then h1 (z0, x) else h2 (w0, x)) = f x
    rw [if_pos rfl, h10]
  · show (if w1 = w0 then h1 (z1, x) else h2 (w1, x)) = k x
    split_ifs with hw
    · rw [hgx1, ← hgx2, ← hw, h21]
    · exact h21 x

end OMA.H492323

open OMA.H492323 OMA.S_mo_492323 in
theorem OMA.solution : type_of% @OMA.S_mo_492323.main := by
  intro X Y W _ _ _ f g
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f', hf1, hf2⟩ ⟨g', hg1, hg2⟩
    refine ⟨f'.comp g', ?_, ?_⟩
    · have h1 := ch_comp_left (ch_comp_right hf1 g') g
      exact ch_trans (ch_congr h1 (fun _ => rfl) (fun _ => rfl)) hg1
    · have h1 := ch_comp_left (ch_comp_right hg2 f) f'
      exact ch_trans (ch_congr h1 (fun _ => rfl) (fun _ => rfl)) hf2
  · rintro ⟨f', hf1, hf2⟩ ⟨u, hu1, hu2⟩
    refine ⟨f.comp u, ch_congr hu1 (fun _ => rfl) (fun _ => rfl), ?_⟩
    have s1 := ch_comp_left (ch_symm hf1) ((f.comp u).comp g)
    have s2 := ch_comp_left (ch_comp_right hu2 f') f
    have s3 : CHomotopic ((f.comp u).comp g) ((f.comp u).comp g) := ch_refl _
    have t1 := ch_trans (ch_congr s3 (fun _ => rfl) (fun _ => rfl) :
      CHomotopic ((f.comp u).comp g) (((f.comp u).comp g).comp (ContinuousMap.id Y))) s1
    have t2 := ch_trans (ch_congr t1 (fun _ => rfl) (fun _ => rfl) :
      CHomotopic ((f.comp u).comp g) (f.comp ((u.comp (g.comp f)).comp f'))) s2
    exact ch_trans (ch_congr t2 (fun _ => rfl) (fun _ => rfl) :
      CHomotopic ((f.comp u).comp g) (f.comp f')) hf1
  · rintro ⟨g', hg1, hg2⟩ ⟨u, hu1, hu2⟩
    refine ⟨u.comp g, ?_, ch_congr hu2 (fun _ => rfl) (fun _ => rfl)⟩
    have s1 := ch_comp_right (ch_symm hg2) ((f.comp u).comp g)
    have s2 := ch_comp_right (ch_comp_left hu1 g') g
    have s3 : CHomotopic ((f.comp u).comp g) ((f.comp u).comp g) := ch_refl _
    have t1 := ch_trans (ch_congr s3 (fun _ => rfl) (fun _ => rfl) :
      CHomotopic ((f.comp u).comp g) ((ContinuousMap.id Y).comp ((f.comp u).comp g))) s1
    have t2 := ch_trans (ch_congr t1 (fun _ => rfl) (fun _ => rfl) :
      CHomotopic ((f.comp u).comp g) ((g'.comp ((g.comp f).comp u)).comp g)) s2
    exact ch_trans (ch_congr t2 (fun _ => rfl) (fun _ => rfl) :
      CHomotopic (f.comp (u.comp g)) (g'.comp g)) hg2
