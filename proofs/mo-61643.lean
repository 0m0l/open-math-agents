import OMAStatements.S_mo_61643

section

open Filter OMA.S_mo_61643

namespace CyclicColors

theorem memSquare (p q : Cell) (n : ℕ) : q ∈ square p n ↔
    p.1-n ≤ q.1 ∧ q.1 ≤ p.1+n ∧ p.2-n ≤ q.2 ∧ q.2 ≤ p.2+n := by
  rw [square,Finset.mem_Icc]
  change ((_ ∧ _) ∧ (_ ∧ _)) ↔ _
  tauto

theorem selfSquare (p : Cell) (n : ℕ) : p ∈ square p n := (memSquare ..).mpr (by omega)

theorem spread (p q : Cell) (n : ℕ) : q ∈ square p (n+1) ↔
    ∃ a ∈ square p 1, q ∈ square a n := by
  let next (x y : ℤ) := if x < y then x+1 else if y<x then x-1 else x
  constructor
  · intro h
    obtain ⟨h1,h2,h3,h4⟩ := (memSquare ..).mp h
    have ax (x y : ℤ) (hl : x-(n+1:ℕ) ≤ y) (hu : y ≤ x+(n+1:ℕ)) :
        x-1 ≤ next x y ∧ next x y ≤ x+1 ∧ next x y-n ≤ y ∧ y ≤ next x y+n := by
      dsimp [next]
      split_ifs <;> omega
    obtain ⟨a,b,c,d⟩ := ax _ _ h1 h2
    obtain ⟨e,f,g,h⟩ := ax _ _ h3 h4
    exact ⟨(next p.1 q.1,next p.2 q.2),(memSquare ..).mpr ⟨a,b,e,f⟩,(memSquare ..).mpr ⟨c,d,g,h⟩⟩
  · rintro ⟨a,ha,hq⟩
    obtain ⟨h1,h2,h3,h4⟩ := (memSquare ..).mp ha
    obtain ⟨g1,g2,g3,g4⟩ := (memSquare ..).mp hq
    apply (memSquare ..).mpr
    push_cast at *
    omega

theorem inSomeSquare (p q : Cell) : ∃ n : ℕ, q ∈ square p n := by
  refine ⟨(q.1-p.1).natAbs+(q.2-p.2).natAbs,(memSquare ..).mpr ?_⟩
  push_cast
  have h1 := abs_le.mp (le_refl |q.1-p.1|)
  have h2 := abs_le.mp (le_refl |q.2-p.2|)
  have h3 := abs_nonneg (q.1-p.1)
  have h4 := abs_nonneg (q.2-p.2)
  omega

theorem selected (s : State) (p : Cell) (h : (options s p).Nonempty) :
    ∃ q ∈ square p 1, s q ≠ s p ∧ step s p = s q ∧
      ∀ a ∈ square p 1, s a ≠ s p → distanceCW (s p) (s q) ≤ distanceCW (s p) (s a) := by
  let H := (options s p).exists_min_image (fun q ↦ distanceCW (s p) (s q)) h
  have hh := Classical.choose_spec H
  obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hh.1
  exact ⟨_,hm,hd,by simp [step,h,H],fun a ha hne ↦ hh.2 a (Finset.mem_filter.mpr ⟨ha,hne⟩)⟩

theorem same (s : State) (p : Cell) :
    step s p = s p ↔ ∀ q ∈ square p 1, s q = s p := by
  by_cases h : (options s p).Nonempty
  · obtain ⟨q,hq,hn,hs,_⟩ := selected s p h
    exact ⟨fun e ↦ False.elim (hn (hs.symm.trans e)),fun e ↦ False.elim (hn (e q hq))⟩
  · refine ⟨fun _ q hq ↦ ?_,fun _ ↦ by simp [step,h]⟩
    by_contra hn
    exact h ⟨q,Finset.mem_filter.mpr ⟨hq,hn⟩⟩

theorem inherits (s : State) (p : Cell) : ∃ q ∈ square p 1, step s p = s q := by
  by_cases h : (options s p).Nonempty
  · obtain ⟨q,hq,_,hs,_⟩ := selected s p h
    exact ⟨q,hq,hs⟩
  · exact ⟨p,selfSquare p _,by simp [step,h]⟩

theorem run_succ (s : State) (t : ℕ) : run s (t+1) = step (run s t) :=
  Function.iterate_succ_apply' step t s

theorem cone (s : State) (p : Cell) (a : Color) (T : ℕ) :
    (∀ t ≤ T, run s t p = a) ↔ ∀ q ∈ square p T, s q = a := by
  induction T generalizing p with
  | zero =>
    simp [square,run]
  | succ n ih =>
    constructor
    · intro h q hq
      obtain ⟨v,hv,hq⟩ := (spread ..).mp hq
      apply (ih v).mp _ q hq
      intro t ht
      have h0 := h t (by omega)
      have h1 := h (t+1) (by omega)
      rw [run_succ] at h1
      exact ((same ..).mp (h1.trans h0.symm) v hv).trans h0
    · intro h
      have H (v) (hv : v ∈ square p 1) := (ih v).mpr
        (fun q hq ↦ h q ((spread ..).mpr ⟨v,hv,hq⟩))
      rintro (_|t) ht
      · exact H p (selfSquare ..) 0 (Nat.zero_le _)
      · rw [run_succ]
        obtain ⟨q,hq,he⟩ := inherits (run s t) p
        exact he.trans (H q hq t (by omega))

theorem reverseUniform (s : State) (a : Color) (h : ∀ p, step s p=a) : ∀ q, s q=a := by
  obtain ⟨p,_,hp⟩ := inherits s (0,0)
  have hp0 := hp.symm.trans (h (0,0))
  have fill (n : ℕ) : ∀ q ∈ square p n, s q=a := by
    induction n with
    | zero => simpa [square] using hp0
    | succ n ih =>
      intro q hq
      obtain ⟨b,hb,hq'⟩ := (spread q p n).mp (by
        have := (memSquare ..).mp hq
        apply (memSquare ..).mpr; omega)
      have hb' : b ∈ square p n := (memSquare ..).mpr (by have := (memSquare ..).mp hq'; omega)
      have hqb : q ∈ square b 1 := (memSquare ..).mpr (by have := (memSquare ..).mp hb; omega)
      exact ((same ..).mp ((h b).trans (ih b hb').symm) q hqb).trans (ih b hb')
  intro q
  obtain ⟨n,hn⟩ := inSomeSquare p q
  exact fill n q hn

theorem frequent (s : State) (nonconst : ∃ p q, s p ≠ s q) (p : Cell) :
    ∃ᶠ t : ℕ in atTop, run s (t+1) p ≠ run s t p := by
  by_contra hn
  simp only [not_frequently,not_not,eventually_atTop] at hn
  obtain ⟨N,hN⟩ := hn
  let a := run s N p
  have hs (t : ℕ) : run (run s N) t p = a := by
    change step^[t] (step^[N] s) p = _
    rw [← Function.iterate_add_apply]
    induction t with
    | zero => simp [a,run]
    | succ t ih =>
      rw [show t+1+N=(t+N)+1 by omega]
      exact (hN (t+N) (by omega)).trans ih
  have allN (q : Cell) : run s N q=a := by
    obtain ⟨n,hn⟩ := inSomeSquare p q
    exact (cone _ _ _ n).mp (fun t _ ↦ hs t) q hn
  have back (t : ℕ) : (∀ q, run s t q=a) → ∀ q, s q=a := by
    induction t with
    | zero => exact id
    | succ t ih =>
      intro h
      exact ih (reverseUniform _ a (fun q ↦ by simpa [run_succ] using h q))
  obtain ⟨q,v,ne⟩ := nonconst
  exact ne ((back N allN q).trans (back N allN v).symm)

end CyclicColors
end

section

open Filter MeasureTheory Set OMA.S_mo_61643

namespace CyclicColors

theorem squareMass (μ : Measure Color) [IsProbabilityMeasure μ] (p : Cell) (a : Color) (T : ℕ) :
    law μ {s | ∀ t ≤ T, run s t p=a} = (μ {a})^((2*T+1)^2) := by
  have eq : {s | ∀ t ≤ T, run s t p=a} = (↑(square p T) : Set Cell).pi (fun _ ↦ {a}) := by
    ext s
    exact cone s p a T
  have card : (square p T).card = (2*T+1)^2 := by
    rw [square,Finset.card_Icc_prod]
    simp only [Int.card_Icc]
    have ax (z : ℤ) : (z+T+1-(z-T)).toNat = 2*T+1 := by omega
    simp [ax,pow_two]
  rw [eq,law,Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton a)]
  simp [card]

theorem distinct (μ : Measure Color) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ s ∂law μ, Function.Injective s := by
  have one (p q : Cell) (hne : p ≠ q) : ∀ᵐ s ∂law μ, s p ≠ s q := by
    have H : ∀ᵐ u : Color × Color ∂μ.prod μ, u.1 ≠ u.2 := by
      apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
      exact Eventually.of_forall fun x ↦ by
        rw [ae_iff]
        simpa [eq_comm] using measure_singleton (μ:=μ) x
    have eq := Measure.infinitePi_map_eval_prod (P:=fun _ : Cell ↦ μ) hne
    rw [← eq] at H
    exact ae_of_ae_map (f:=fun s : State ↦ (s p,s q)) (p:=fun u : Color × Color ↦ u.1 ≠ u.2) (by fun_prop) H
  have h : ∀ p q : Cell, ∀ᵐ s ∂law μ, s p = s q → p=q := by
    intro p q
    by_cases h : p=q
    · exact Eventually.of_forall fun _ _ ↦ h
    · filter_upwards [one p q h] with s hs using fun eq ↦ (hs eq).elim
  exact ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun q ↦ h p q

def band (a b : ℝ) : Set Color := Subtype.val ⁻¹' Ioo a b

theorem bandMeasure (μ : Measure Color) [μ.IsOpenPosMeasure] {a b : ℝ} (ha : 0 ≤ a)
    (hab : a<b) (hb : b ≤ 1) : 0 < μ (band a b) := by
  apply (show IsOpen (band a b) from isOpen_Ioo.preimage continuous_subtype_val).measure_pos μ
  refine ⟨⟨(a+b)/2,by constructor <;> linarith⟩,?_⟩
  change a < (a+b)/2 ∧ (a+b)/2 < b
  constructor <;> linarith

theorem cylinderPos (μ : Measure Color) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (F : Finset Cell) (a b : Cell → ℝ)
    (bounds : ∀ q ∈ F, 0 ≤ a q ∧ a q < b q ∧ b q ≤ 1) :
    0 < law μ ((↑F : Set Cell).pi (fun q ↦ band (a q) (b q))) := by
  rw [law,Measure.infinitePi_pi _ (s:=F) (t:=fun q ↦ band (a q) (b q)) (fun _ _ ↦ (isOpen_Ioo.preimage continuous_subtype_val).measurableSet)]
  exact (Finset.prod_ne_zero_iff.mpr (fun q hq ↦ (bandMeasure μ (bounds q hq).1 (bounds q hq).2.1 (bounds q hq).2.2).ne')).bot_lt

end CyclicColors
end

section

open MeasureTheory Set OMA.S_mo_61643

namespace CyclicColors

abbrev hub : Cell := (0,0)
abbrev west : Cell := (-1,0)
abbrev east : Cell := (1,0)

def expandRank (q : Cell) : ℝ := if q=hub then 5 else if q=west ∨ q=east then 3 else 1
noncomputable def vanishRank (q : Cell) : ℝ := if q=hub then 1 else if q ∈ square hub 1 then 5 else 8

theorem earlier {a b c : Color} (hab : a<b) (hca : c<a) : distanceCW a b < distanceCW a c := by
  rw [distanceCW,if_pos hab,distanceCW,if_neg hca.not_gt]
  linarith [b.2.2,c.2.1]

def patch (rank : Cell → ℝ) : Set State :=
  (↑(square hub 2) : Set Cell).pi (fun q ↦ band (rank q/10) ((rank q+1)/10))

theorem patch_pos (μ : Measure Color) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (rank : Cell → ℝ) (hr : ∀ q, 0 ≤ rank q ∧ rank q ≤ 9) : 0 < law μ (patch rank) := by
  apply cylinderPos
  intro q _
  obtain ⟨hl,hu⟩ := hr q
  exact ⟨by linarith,by linarith,by linarith⟩

theorem phaseLt {s : State} {rank : Cell → ℝ} (h : s ∈ patch rank) {p q : Cell}
    (hp : p ∈ square hub 2) (hq : q ∈ square hub 2) (hr : rank p+1 ≤ rank q) : s p < s q := by
  have H := h p hp
  have J := h q hq
  change rank p/10 < (s p:ℝ) ∧ (s p:ℝ) < (rank p+1)/10 at H
  change rank q/10 < (s q:ℝ) ∧ (s q:ℝ) < (rank q+1)/10 at J
  change (s p:ℝ) < (s q:ℝ)
  linarith

theorem growth (μ : Measure Color) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] :
    0 < law μ {s | ∃ p q : Cell, p ≠ q ∧ step s p = s hub ∧ step s q = s hub} := by
  have pos := patch_pos μ expandRank (by intro q; unfold expandRank; split_ifs <;> norm_num)
  apply pos.trans_le (measure_mono _)
  intro s hs
  have win (p : Cell) (hp : p=west ∨ p=east) : step s p = s hub := by
    have h1 : p ∈ square hub 1 := by rcases hp with rfl|rfl <;> decide
    have h2 : p ∈ square hub 2 := by rcases hp with rfl|rfl <;> decide
    have hh : hub ∈ square p 1 := by rcases hp with rfl|rfl <;> decide
    have rankp : expandRank p = 3 := by rcases hp with rfl|rfl <;> norm_num [expandRank]
    have lt : s p < s hub := phaseLt hs h2 (selfSquare ..) (by rw [rankp]; norm_num [expandRank])
    obtain ⟨b,hb,ne,chosen,best⟩ := selected s p
      ⟨hub,Finset.mem_filter.mpr ⟨hh,lt.ne'⟩⟩
    by_cases bh : b=hub
    · simpa [bh] using chosen
    have bp : b ≠ p := fun eq ↦ ne (congrArg s eq)
    have sides : ¬ (b=west ∨ b=east) := by
      rintro (rfl|rfl) <;> rcases hp with rfl|rfl
      · exact bp rfl
      · exact (by decide : west ∉ square east 1) hb
      · exact (by decide : east ∉ square west 1) hb
      · exact bp rfl
    have b2 : b ∈ square hub 2 := (spread hub b 1).mpr ⟨p,h1,hb⟩
    have lb : s b < s p := phaseLt hs b2 h2 (by rw [rankp]; norm_num [expandRank,bh,sides])
    exact False.elim ((earlier lt lb).not_ge (best hub hh lt.ne'))
  exact ⟨west,east,by decide,win _ (Or.inl rfl),win _ (Or.inr rfl)⟩

theorem loss (μ : Measure Color) [IsProbabilityMeasure μ] [NullSingletonClass μ] [μ.IsOpenPosMeasure] :
    0 < law μ {s | ∀ p : Cell, step s p ≠ s hub} := by
  have pos := patch_pos μ vanishRank (by intro q; unfold vanishRank; split_ifs <;> norm_num)
  apply pos.trans_le (measure_mono_ae _)
  filter_upwards [distinct μ] with s inj
  intro hs p eq
  obtain ⟨q,hq,copy⟩ := inherits s p
  have q0 : q=hub := inj (copy.symm.trans eq)
  subst q
  by_cases p0 : p=hub
  · subst p
    have same' := (same ..).mp eq east (by decide)
    exact (by decide : east ≠ hub) (inj same')
  have p1 : p ∈ square hub 1 := (memSquare ..).mpr (by have := (memSquare ..).mp hq; omega)
  let w : Cell := (2*p.1,2*p.2)
  have ws : w ∈ square p 1 ∧ w ∈ square hub 2 ∧ w ∉ square hub 1 := by
    obtain ⟨a,b,c,d⟩ := (memSquare ..).mp p1
    have hn : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! h
      exact p0 (Prod.ext h.1 h.2)
    simp only [memSquare]
    dsimp [w,hub] at *
    omega
  have wh : w ≠ hub := fun h ↦ ws.2.2 (h ▸ selfSquare ..)
  have p2 : p ∈ square hub 2 := (spread hub p 1).mpr ⟨p,p1,selfSquare ..⟩
  have pt : vanishRank p=5 := by simp [vanishRank,p0,p1]
  have wt : vanishRank w=8 := by simp [vanishRank,wh,ws.2.2]
  have lt : s hub < s p := phaseLt hs (selfSquare ..) p2 (by rw [pt]; norm_num [vanishRank])
  have gt : s p < s w := phaseLt hs p2 ws.2.1 (by rw [pt,wt]; norm_num)
  obtain ⟨j,hj,_,hj',best⟩ := selected s p
    ⟨w,Finset.mem_filter.mpr ⟨ws.1,gt.ne'⟩⟩
  have cost := best w ws.1 gt.ne'
  rw [← hj',eq] at cost
  exact (earlier gt lt).not_ge cost

end CyclicColors

theorem OMA.solution : type_of% @OMA.S_mo_61643.main := by
  refine ⟨CyclicColors.cone,CyclicColors.frequent,CyclicColors.squareMass,?_⟩
  intro μ _ _ _
  refine ⟨?_,CyclicColors.growth μ,CyclicColors.loss μ⟩
  filter_upwards [CyclicColors.distinct μ] with s inj
  exact CyclicColors.frequent s ⟨CyclicColors.west,CyclicColors.east,inj.ne (by decide)⟩
end
