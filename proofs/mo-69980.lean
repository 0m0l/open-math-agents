import OMAStatements.S_mo_69980
import Mathlib
namespace OMA_H_O
open scoped ContDiff Topology
open OMA.S_mo_69980 OMA.S_mo_69980.BalancedSurgery Filter
variable {r : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma law (A : Atlas r X) (w : A.Idx → Model r → Form r)
    (hw : ∀ i j x, x ∈ (A.c i).source → x ∈ (A.c j).source →
      ∀ v : Fin (r * 2) → Model r, w i (A.c i x) v =
        w j (A.c j x) (fun a =>
          fderiv ℝ (fun z => A.c j ((A.c i).symm z)) (A.c i x) (v a)))
    (p q : A.Idx) (x : X) (hp : x ∈ (A.c p).source) (hq : x ∈ (A.c q).source)
    (T : Model r → Model r) (z z' : Model r) (hz : A.c p x = z) (hz' : A.c q x = z')
    (hT : T =ᶠ[𝓝 z] fun z => A.c q ((A.c p).symm z)) (v : Fin (r * 2) → Model r) :
    w p z v = w q z' (fun a => fderiv ℝ T z (v a)) := by
  rw [hT.fderiv_eq]
  subst hz hz'
  exact hw p q x hp hq v

lemma pos_add {a b : Form r} (ha : Positive a) (hb : Positive b) : Positive (a + b) := by
  refine ⟨fun u hu v => ?_, fun v hv => ?_⟩
  · change a _ + b _ = a v + b v
    rw [ha.1 u hu v, hb.1 u hu v]
  · exact add_pos (ha.2 v hv) (hb.2 v hv)

lemma mate_symm {A : Atlas r X} {B : Atlas r Y} (S : Twist A B) (i : A.Idx) (p : X)
    (hp : p ∈ (A.c i).source) :
    S.g p ∈ (A.c (S.mate i)).source ∧ A.c (S.mate i) (S.g p) = A.c i p := by
  have h1 := S.paired i (A.c i p) ((A.c i).map_source hp)
  rw [(A.c i).left_inv hp] at h1
  have h2 : A.c i p ∈ (A.c (S.mate i)).target := by
    rw [S.sameRange]; exact (A.c i).map_source hp
  rw [← h1]
  exact ⟨(A.c (S.mate i)).map_target h2, (A.c (S.mate i)).right_inv h2⟩

lemma ins {A : Atlas r X} {B : Atlas r Y} (S : Twist A B) (j : B.Idx) (q : X)
    (hq : q ∈ (A.c (S.old j)).source) :
    B.c j (S.piece (S.side j) q) = A.c (S.old j) q := by
  have h : A.c (S.old j) q ∈ (B.c j).target := by
    rw [← S.range_eq]; exact (A.c _).map_source hq
  have h1 := S.insertChart j _ h
  rw [(A.c _).left_inv hq] at h1
  rw [h1, (B.c j).right_inv h]

lemma go (A : Atlas r X) (B : Atlas r Y) (S : Twist A B) (h : Balanced A) : Balanced B := by
  obtain ⟨w, h1, h2⟩ := h
  refine ⟨fun i z => w (S.old i) z + w (S.mate (S.old i)) z, ?_, ?_⟩
  · intro i z hz
    rw [← S.range_eq] at hz
    obtain ⟨a1, a2, a3⟩ := h1 _ z hz
    rw [← S.sameRange] at hz
    obtain ⟨b1, b2, b3⟩ := h1 _ z hz
    refine ⟨a1.add b1, ?_, pos_add a3 b3⟩
    have := extDeriv_add (a1.differentiableAt (by simp)) (b1.differentiableAt (by simp))
    refine Eq.trans this ?_
    rw [a2, b2, add_zero]
  · intro i j y hi hj v
    set z := B.c i y with hzdef
    have hzB : z ∈ (B.c i).target := (B.c i).map_source hi
    have hz : z ∈ (A.c (S.old i)).target := by rw [S.range_eq]; exact hzB
    have hzB' : B.c j y ∈ (B.c j).target := (B.c j).map_source hj
    have hz' : B.c j y ∈ (A.c (S.old j)).target := by rw [S.range_eq]; exact hzB'
    set a := (A.c (S.old i)).symm z with ha
    set a' := (A.c (S.old j)).symm (B.c j y) with ha'
    have has : a ∈ (A.c (S.old i)).source := (A.c _).map_target hz
    have has' : a' ∈ (A.c (S.old j)).source := (A.c _).map_target hz'
    have haz : A.c (S.old i) a = z := (A.c _).right_inv hz
    have haz' : A.c (S.old j) a' = B.c j y := (A.c _).right_inv hz'
    have hpa : S.piece (S.side i) a = y := by
      rw [ha, S.insertChart i z hzB, hzdef, (B.c i).left_inv hi]
    have hpa' : S.piece (S.side j) a' = y := by
      rw [ha', S.insertChart j _ hzB', (B.c j).left_inv hj]
    have hct : ContinuousAt (A.c (S.old i)).symm z := (A.c (S.old i)).continuousAt_symm hz
    have hnt : ∀ᶠ t in 𝓝 z, t ∈ (A.c (S.old i)).target := (A.c _).open_target.mem_nhds hz
    have hcase : (a' = a ∧ ∀ᶠ t in 𝓝 z, S.piece (S.side i) ((A.c (S.old i)).symm t)
          = S.piece (S.side j) ((A.c (S.old i)).symm t)) ∨
        (a' = S.g a ∧ ∀ᶠ t in 𝓝 z, S.piece (S.side i) ((A.c (S.old i)).symm t)
          = S.piece (S.side j) (S.g ((A.c (S.old i)).symm t))) := by
      have hsi := S.inside i has
      have hsj := S.inside j has'
      by_cases hs : S.side i = S.side j
      · left
        rw [← hs] at hpa' hsj
        exact ⟨(S.piece (S.side i)).injOn hsj hsi (hpa'.trans hpa.symm),
          Eventually.of_forall fun t => by rw [hs]⟩
      · have hov : ∀ b d, b ≠ d → S.fixedEnd ∪ S.movingEnd ⊆ (S.piece b).source := by
          intro b d _ x hx
          rw [← S.overlap] at hx
          cases b
          · exact hx.1
          · exact hx.2
        have hne : S.side j ≠ S.side i := fun h => hs h.symm
        rcases (S.seam _ _ hs a hsi a' hsj).1 (hpa.trans hpa'.symm) with ⟨hf, he⟩ | ⟨hf, he⟩
        · left
          refine ⟨he, ?_⟩
          filter_upwards [hct.eventually (S.openFixed.mem_nhds hf)] with t ht
          exact (S.seam _ _ hs _ (hov _ _ hs (Or.inl ht)) _ (hov _ _ hne (Or.inl ht))).2
            (Or.inl ⟨ht, rfl⟩)
        · right
          refine ⟨he, ?_⟩
          filter_upwards [hct.eventually (S.openMoving.mem_nhds hf)] with t ht
          exact (S.seam _ _ hs _ (hov _ _ hs (Or.inr ht)) _
            (hov _ _ hne (Or.inr (S.stable ht)))).2 (Or.inr ⟨ht, rfl⟩)
    obtain ⟨m1, m2⟩ := mate_symm S _ a has
    have hins : ∀ t ∈ (A.c (S.old i)).target,
        (B.c i).symm t = S.piece (S.side i) ((A.c (S.old i)).symm t) := fun t ht =>
      (S.insertChart i t (by rw [← S.range_eq]; exact ht)).symm
    change w _ z v + w _ z v = w _ (B.c j y) _ + w _ (B.c j y) _
    rcases hcase with ⟨he, hev⟩ | ⟨he, hev⟩
    · rw [he] at has' haz'
      have hns := hct.eventually ((A.c (S.old j)).open_source.mem_nhds has')
      obtain ⟨n1, n2⟩ := mate_symm S _ a has'
      congr 1
      · refine law A w h2 _ _ a has has' _ _ _ haz haz' ?_ v
        filter_upwards [hnt, hev, hns] with t t1 t2 t3
        rw [hins t t1, t2, ins S j _ t3]
      · refine law A w h2 _ _ (S.g a) m1 n1 _ _ _ (m2.trans haz) (n2.trans haz') ?_ v
        filter_upwards [hnt, hev, hns] with t t1 t2 t3
        rw [hins t t1, t2, ins S j _ t3, S.paired _ t t1, (mate_symm S _ _ t3).2]
    · rw [he] at has' haz'
      have hns : ∀ᶠ t in 𝓝 z, S.g ((A.c (S.old i)).symm t) ∈ (A.c (S.old j)).source :=
        (S.g.continuous.continuousAt.comp hct).eventually
        ((A.c (S.old j)).open_source.mem_nhds has')
      obtain ⟨n1, n2⟩ := mate_symm S _ _ has'
      rw [S.invol a] at n1 n2
      rw [add_comm]
      congr 1
      · refine law A w h2 _ _ (S.g a) m1 has' _ _ _ (m2.trans haz) haz' ?_ v
        filter_upwards [hnt, hev, hns] with t t1 t2 t3
        rw [hins t t1, t2, ins S j _ t3, S.paired _ t t1]
      · refine law A w h2 _ _ a has n1 _ _ _ haz (n2.trans haz') ?_ v
        filter_upwards [hnt, hev, hns] with t t1 t2 t3
        have := (mate_symm S _ _ t3).2
        rw [S.invol] at this
        rw [hins t t1, t2, ins S j _ t3, this]
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_69980.main := by
  intro r M N _ _ _ _ _ _ _ _ A B hS h
  obtain ⟨S⟩ := hS
  exact OMA_H_O.go A B S h
