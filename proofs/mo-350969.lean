import OMAStatements.S_mo_350969

namespace OMA.S_mo_350969
open Set

private noncomputable def peak (f : Curve) := sSup (range f)

private theorem peak_spec (f : Curve) : IsGreatest (range f) (peak f) := by
  obtain ⟨i, _, hi, hb⟩ := isCompact_univ.exists_sSup_image_eq_and_ge
    (Set.univ_nonempty : (Set.univ : Set I).Nonempty) f.continuous.continuousOn
  simp only [Set.image_univ] at hi
  refine ⟨⟨i, hi.symm⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  change f j ≤ sSup (range f)
  rw [hi]
  exact hb j (mem_univ j)

private theorem continuous_peak : Continuous peak := by
  change Continuous fun f : Curve => sSup (range fun t => f t)
  simpa only [Set.image_univ] using (isCompact_univ.continuous_sSup (f := fun (f : Curve) (t : I) => f t)
    (show Continuous _ from continuous_eval))

private def space (a b : ℝ) (S : Set ℝ) : Set Curve := {f | f 0 = a ∧ f 1 = b ∧ peak f ∈ S}
private def P := space (-1) 0 {0, 2}
private def Q := space (-1) 0 (insert 0 (Icc 2 3))
private def R := space 0 1 {1, 3}

private theorem admissible_space (a b : ℝ) (S : Set ℝ) : Admissible a b (space a b S) := by
  refine ⟨fun _ h => ⟨h.1, h.2.1⟩, ?_⟩
  intro f hf e _ e0 e1
  have hr : range (f.comp ⟨e, e.continuous⟩) = range f := by
    ext x
    exact ⟨fun ⟨t,h⟩ => ⟨e t,h⟩, fun ⟨t,h⟩ => ⟨e.symm t, by change f (e (e.symm t)) = x; simpa using h⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · change f (e 0) = a; rw [e0]; exact hf.1
  · change f (e 1) = b; rw [e1]; exact hf.2.1
  · change sSup (range (f.comp ⟨e, e.continuous⟩)) ∈ S
    rw [hr]; exact hf.2.2

private def clip (c : ℝ) (f : Curve) : Curve := ⟨fun t => min (f t) c, by fun_prop⟩

private theorem peak_clip (c : ℝ) (f : Curve) : peak (clip c f) = min (peak f) c := by
  obtain ⟨⟨i, hi⟩, hb⟩ := peak_spec f
  apply (peak_spec _).unique
  exact ⟨⟨i, congrArg (fun z => min z c) hi⟩,
    fun _ ⟨t, ht⟩ => ht ▸ min_le_min_right c (hb ⟨t,rfl⟩)⟩

private def deform : C(I × Q, Curve) :=
  ⟨fun p => clip (3 - (p.1 : ℝ)) p.2.1,
   ContinuousMap.continuous_of_continuous_uncurry _ (by
     change Continuous fun p : (I × Q) × I => min (p.1.2.1 p.2) (3 - p.1.1.1)
     fun_prop)⟩

private theorem inclusion : P ⊆ Q := by
  rintro f ⟨a,b, h | h⟩
  · exact ⟨a,b,Or.inl h⟩
  · exact ⟨a,b,Or.inr (by change 2 ≤ peak f ∧ peak f ≤ 3; rw [Set.mem_singleton_iff.mp h]; norm_num)⟩

private theorem hd (t : I) (q : Q) :
    deform (t,q) ∈ Q ∧ (t = 1 → deform (t,q) ∈ P) ∧
    ((t = 0 ∨ q.1 ∈ P) → deform (t,q) = q.1) := by
  obtain ⟨ha, hb, hrs⟩ := q.2
  change peak q.1 = 0 ∨ (2 ≤ peak q.1 ∧ peak q.1 ≤ 3) at hrs
  have hcut : 2 ≤ 3 - (t : ℝ) := by linarith [t.2.2]
  have he0 : deform (t,q) 0 = -1 := by
    change min (q.1 0) (3 - t.1) = -1
    rw [ha, min_eq_left (by linarith)]
  have he1 : deform (t,q) 1 = 0 := by
    change min (q.1 1) (3 - t.1) = 0
    rw [hb, min_eq_left (by linarith)]
  have hp : peak (deform (t,q)) = min (peak q.1) (3 - t.1) := peak_clip ..
  refine ⟨⟨he0, he1, ?_⟩, fun ht => ⟨he0, he1, ?_⟩, ?_⟩
  · change peak _ = 0 ∨ (2 ≤ peak _ ∧ peak _ ≤ 3)
    rw [hp]; rcases hrs with h | h
    · left; rw [h, min_eq_left (by linarith)]
    · exact Or.inr ⟨le_min h.1 hcut, (min_le_left ..).trans h.2⟩
  · change peak _ = 0 ∨ peak _ = 2
    rw [hp, ht]; change min (peak q.1) (3 - 1) = 0 ∨ min (peak q.1) (3 - 1) = 2
    rcases hrs with h | h
    · left; rw [h]; norm_num
    · right; rw [min_eq_right (by linarith [h.1])]; norm_num
  · intro ht
    have bound : peak q.1 ≤ 3 - t.1 := by
      rcases ht with rfl | ht
      · change peak q.1 ≤ 3 - 0; rcases hrs with h | h <;> grind
      · have h : peak q.1 = 0 ∨ peak q.1 = 2 := ht.2.2
        rcases h with h | h <;> linarith
    ext i
    change min (q.1 i) (3 - t.1) = q.1 i
    exact min_eq_left ((peak_spec _).2 ⟨i, rfl⟩ |>.trans bound)

private theorem times_cover (l t : I) : t ∈ range (leftTime l) ∨ t ∈ range (rightTime l) := by
  have l0 : leftTime l 0 = 0 := by simp [leftTime]
  have l1 : leftTime l 1 = l := by simp [leftTime]
  have r0 : rightTime l 0 = l := by simp [rightTime]
  have r1 : rightTime l 1 = 1 := by simp [rightTime]
  rcases le_total t l with h | h
  · left; apply intermediate_value_univ (0 : I) 1 (leftTime l).continuous
    simpa [l0,l1] using And.intro (show 0 ≤ t from t.2.1) h
  · right; apply intermediate_value_univ (0 : I) 1 (rightTime l).continuous
    simpa [r0,r1] using And.intro h (show t ≤ 1 from t.2.2)

private theorem peak_split (l : I) (f : Curve) :
    peak f = max (peak (f.comp (leftTime l))) (peak (f.comp (rightTime l))) := by
  apply le_antisymm
  · obtain ⟨⟨t,ht⟩,_⟩ := peak_spec f
    rcases times_cover l t with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;> rw [← ht]
    · exact le_max_of_le_left ((peak_spec (f.comp (leftTime l))).2 ⟨s,rfl⟩)
    · exact le_max_of_le_right ((peak_spec (f.comp (rightTime l))).2 ⟨s,rfl⟩)
  · apply max_le
    · obtain ⟨⟨s,hs⟩,_⟩ := peak_spec (f.comp (leftTime l))
      exact (peak_spec f).2 ⟨_,hs⟩
    · obtain ⟨⟨s,hs⟩,_⟩ := peak_spec (f.comp (rightTime l))
      exact (peak_spec f).2 ⟨_,hs⟩

private theorem discrete_peaks {f : Curve} (hf : f ∈ compose P R) :
    peak f = 1 ∨ peak f = 2 ∨ peak f = 3 := by
  obtain ⟨l, _, _, p, r⟩ := hf
  have hp : peak _ = 0 ∨ peak _ = 2 := p.2.2
  have hr : peak _ = 1 ∨ peak _ = 3 := r.2.2
  rw [peak_split l f]
  rcases hp with hp|hp <;> rcases hr with hr|hr <;> rw [hp,hr] <;> norm_num

private def wave (x : ℝ) : ℝ :=
  min (4*x-1) 0 + max (3 - |12*x-6|) 0 + max (4*x-3) 0

private def shape (h : ℝ) : Curve := ⟨fun t => min h (wave t), by unfold wave; fun_prop⟩

private noncomputable def quarter : I := ⟨1/4, by constructor <;> norm_num⟩
private noncomputable def threeQuarters : I := ⟨3/4, by constructor <;> norm_num⟩

private lemma rt (l t : I) : ((rightTime l t : I) : ℝ) = 1 - (1-l.1)*(1-t.1) := rfl
private lemma lt' (l t : I) : ((leftTime l t : I) : ℝ) = l.1*t.1 := rfl

private theorem peak_eq {f : Curve} {x : ℝ} (h : ∀ i, f i ≤ x) (i : I) (hi : f i = x) : peak f = x :=
  (peak_spec f).unique ⟨⟨i,hi⟩,fun _ ⟨j,hj⟩ => hj ▸ h j⟩

private lemma wave_first {x : ℝ} (hx : x ≤ 1/4) : wave x = 4*x-1 := by
  unfold wave
  rw [abs_of_nonpos (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

private lemma wave_last {x : ℝ} (hx : 3/4 ≤ x) : wave x = 4*x-3 := by
  unfold wave
  rw [abs_of_nonneg (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_left (by linarith)]
  ring

private lemma cap_proper {h : ℝ} (hh : 2 ≤ h) :
    (shape h) 0 = -1 ∧ (shape h) 1 = 1 ∧ (shape h) quarter = 0 ∧ (shape h) threeQuarters = 0 := by
  change min h (wave 0) = -1 ∧ min h (wave 1) = 1 ∧
    min h (wave (1/4)) = 0 ∧ min h (wave (3/4)) = 0
  norm_num [wave, min_def,max_def,abs_of_nonpos,abs_of_nonneg] <;> grind

private lemma peak_at_mid {h : ℝ} (hh : h ≤ 3) :
    min h (wave (1/2)) = h := by norm_num [wave, min_eq_left hh]

private lemma left_late_peak {h : ℝ} (hh : h ≤ 3) :
    peak ((shape h).comp (leftTime threeQuarters)) = h := by
  refine peak_eq (fun _ => min_le_left ..) ⟨2/3, by constructor <;> norm_num⟩ ?_
  change min h (wave ((3/4)*(2/3))) = h
  convert peak_at_mid hh using 2; norm_num

private lemma right_late_peak {h : ℝ} (hh : 2 ≤ h) :
    peak ((shape h).comp (rightTime threeQuarters)) = 1 := by
  refine peak_eq ?_ 1 ?_
  · intro t
    change min h (wave (1 - (1 - 3/4) * (1 - t.1))) ≤ 1
    rw [wave_last (by linarith [t.2.1])]
    apply le_trans (min_le_right ..); linarith [t.2.2]
  · simpa [rightTime] using (cap_proper hh).2.1

private lemma left_early_peak : peak ((shape 3).comp (leftTime quarter)) = 0 := by
  refine peak_eq ?_ 1 ?_
  · intro t
    change min 3 (wave ((1/4)*t.1)) ≤ 0
    rw [wave_first (by linarith [t.2.2])]
    apply le_trans (min_le_right ..); linarith [t.2.2]
  · simpa [leftTime] using (cap_proper (h := 3) (by norm_num)).2.2.1

private lemma right_early_peak : peak ((shape 3).comp (rightTime quarter)) = 3 := by
  refine peak_eq (fun _ => min_le_left ..) ⟨1/3, by constructor <;> norm_num⟩ ?_
  change min 3 (wave (1 - (1 - 1/4)*(1 - 1/3))) = 3
  norm_num [wave]

private lemma late {h : ℝ} (hlo : 2 ≤ h) (hhi : h ≤ 3) :
    (shape h).comp (leftTime threeQuarters) ∈ Q ∧
    (shape h).comp (rightTime threeQuarters) ∈ R := by
  obtain ⟨h0,h1,_,h3⟩ := cap_proper hlo
  refine ⟨⟨by simpa [leftTime] using h0, by simpa [leftTime] using h3, Or.inr ?_⟩,
    ⟨by simpa [rightTime] using h3, by simpa [rightTime] using h1, Or.inl (right_late_peak hlo)⟩⟩
  rw [left_late_peak hhi]
  exact ⟨hlo,hhi⟩

private lemma shape2_mem : shape 2 ∈ compose P R := by
  obtain ⟨hp,hr⟩ := late (h := 2) (by norm_num) (by norm_num)
  refine ⟨threeQuarters, ?_, ?_, ⟨hp.1,hp.2.1, Or.inr ?_⟩,hr⟩
  · change (0:ℝ) < 3/4; norm_num
  · change (3/4:ℝ) < 1; norm_num
  · exact left_late_peak (by norm_num)

private lemma shape3_mem : shape 3 ∈ compose P R := by
  obtain ⟨h0,h1,hq,_⟩ := cap_proper (h := 3) (by norm_num)
  refine ⟨quarter, ?_, ?_, ⟨by simpa [leftTime] using h0, by simpa [leftTime] using hq,
    Or.inl left_early_peak⟩, ⟨by simpa [rightTime] using hq, by simpa [rightTime] using h1,
    Or.inr right_early_peak⟩⟩
  · change (0:ℝ) < 1/4; norm_num
  · change (1/4:ℝ) < 1; norm_num

private theorem whole_peak {h : ℝ} (hh : h ≤ 3) : peak (shape h) = h := by
  exact peak_eq (fun _ => min_le_left ..) ⟨1/2, by constructor <;> norm_num⟩ (peak_at_mid hh)

private theorem separate : ¬ JoinedIn (compose P R) (shape 2) (shape 3) := by
  rintro ⟨p, hp⟩
  have hc := continuous_peak.comp p.continuous
  have between : (5/2 : ℝ) ∈ Icc ((peak ∘ p) 0) ((peak ∘ p) 1) := by
    simp only [Function.comp_apply, p.source, p.target, whole_peak (h := 2) (by norm_num),
      whole_peak (h := 3) (by norm_num), mem_Icc]; norm_num
  obtain ⟨t,ht⟩ := intermediate_value_univ (0 : I) 1 hc between
  change peak (p t) = 5/2 at ht
  rcases discrete_peaks (hp t) with h | h | h <;> linarith

private theorem join_shapes : JoinedIn (compose Q R) (shape 2) (shape 3) := by
  refine ⟨{toFun := fun t => shape (2+t.1),
           continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _ (by
             change Continuous fun p : I × I => min (2+p.1.1) (wave p.2.1)
             unfold wave; fun_prop),
           source' := by norm_num,
           target' := by norm_num}, ?_⟩
  intro t
  have hm := late (h := 2+t.1) (by linarith [t.2.1]) (by linarith [t.2.2])
  refine ⟨threeQuarters, ?_, ?_, hm⟩
  · change (0:ℝ) < 3/4; norm_num
  · change (3/4:ℝ) < 1; norm_num

end OMA.S_mo_350969

open OMA.S_mo_350969 in
theorem OMA.solution : type_of% @OMA.S_mo_350969.main := by
  exact ⟨P,Q,R,admissible_space ..,admissible_space ..,admissible_space .., inclusion,
    ⟨deform, fun q => (hd 0 q).2.2 (Or.inl rfl), fun q => (hd 1 q).2.1 rfl,
      fun t q => (hd t q).1, fun t q h => (hd t q).2.2 (Or.inr h)⟩,
    shape 2,shape 3,shape2_mem,shape3_mem,separate,join_shapes⟩
