import OMAStatements.S_mo_52799

/-!
Source: https://mathoverflow.net/questions/52799
Credit: @Cameron-Lyons (Codex)

First vary a pencil to obtain a member whose moving curves are
reduced and not contracted. The nonvanishing of one bracket rules
out all extra multiplicities outside a finite set. Next filter
the canonical space by the two orders at each such curve. The loss
of dimension on restriction is at most K.C + 1, and the simultaneous
kernel consists of multiples of the chosen member. This yields
pg - 1 ≤ 2 K.M, which combines with the topological computation of K².
The proper subspace avoidance lemma credits the LTS Wiki below.
-/

namespace OMA.S_mo_52799
noncomputable section
open Module Set
open scoped Classical

variable {F I : Type} [Field F] [Algebra ℂ F]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eab84902afcd866070d019049921c006aa2230c9/proofs/mo-171805.lean#L1079-L1124 (via LTS Wiki)
private lemma exists_notMem_biUnion_proper_subspaces {K V : Type} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (S : Finset (Submodule K V))
    (hprop : ∀ W ∈ S, W ≠ ⊤) : ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert W S hWS ih =>
    obtain ⟨v, hv⟩ := ih fun U hU => hprop U (Finset.mem_insert_of_mem hU)
    by_cases hvW : v ∈ W
    · have hWne : W ≠ ⊤ := hprop W (Finset.mem_insert_self W S)
      obtain ⟨w, hwW⟩ : ∃ w : V, w ∉ W := by
        by_contra hall
        push Not at hall
        exact hWne (eq_top_iff.mpr fun x _ => hall x)
      let bad : Submodule K V → Set K := fun U => { t : K | w + t • v ∈ U }
      have hbad_sub : ∀ U ∈ S, (bad U).Subsingleton := by
        intro U hU t₁ ht₁ t₂ ht₂
        by_contra hne
        have hdiff : (t₁ - t₂) • v ∈ U := by
          have heq : (t₁ - t₂) • v = (w + t₁ • v) - (w + t₂ • v) := by
            rw [sub_smul]; abel
          rw [heq]
          exact U.sub_mem ht₁ ht₂
        have hvU : v ∈ U := by
          have hinv := U.smul_mem (t₁ - t₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
        exact hv U hU hvU
      have hfin : (⋃ U ∈ (S : Set (Submodule K V)), bad U).Finite :=
        S.finite_toSet.biUnion fun U hU => (hbad_sub U hU).finite
      have hne_univ : (Set.univ \ ⋃ U ∈ (S : Set (Submodule K V)), bad U).Nonempty :=
        (Set.infinite_univ.sdiff hfin).nonempty
      obtain ⟨t, _, ht⟩ := hne_univ
      refine ⟨w + t • v, fun U hU => ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hUS
      · intro hmem
        have : w ∈ U := by
          have heq : w = (w + t • v) - t • v := by abel
          rw [heq]
          exact U.sub_mem hmem (U.smul_mem t hvW)
        exact hwW this
      · intro hmem
        exact ht (Set.mem_biUnion hUS hmem)
    · refine ⟨v, fun U hU => ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hUS
      · exact hvW
      · exact hv U hUS

open Submodule
variable {x y : F} {S : Model F I} {B A : Div I} {i : I}

lemma Flag.one (P : Flag F) : P.v 1 = 0 ∧ P.w 1 = 0 := by
  simpa using P.scalar 1 one_ne_zero

def Flag.atLeast (P : Flag F) (a : ℤ) : Submodule ℂ F where
  carrier := {x | x = 0 ∨ a ≤ P.v x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases he : x = 0
    · simpa [he] using hy
    by_cases hf : y = 0
    · simpa [hf] using hx
    by_cases ha : x+y = 0
    · exact Or.inl ha
    exact Or.inr ((le_min (hx.resolve_left he) (hy.resolve_left hf)).trans
      (P.lower _ _ he hf ha))
  smul_mem' := by
    intro c x hx
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    by_cases he : x = 0
    · exact Or.inl (by simp [he])
    right
    rw [Algebra.smul_def,(P.mul _ _
      ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hc) he).1,
      (P.scalar _ hc).1,zero_add]
    exact hx.resolve_left he

lemma Flag.obey {P : Flag F} {a : ℤ} (hx : x ∈ P.atLeast a) (hn : x ≠ 0) :
    a ≤ P.v x := hx.resolve_left hn

lemma Flag.vconst (P : Flag F) (c : ℂ) : P.v (algebraMap ℂ F c) = 0 := by
  by_cases h : c = 0
  · rw [h,map_zero,P.zero]
  · exact (P.scalar _ h).1

lemma Flag.mul_ge (P : Flag F) {a b : ℤ} (hx : a ≤ P.v x) (hy : b ≤ P.v y) :
    x*y ∈ P.atLeast (a+b) := by
  by_cases he : x = 0
  · simp [he]
  by_cases hf : y = 0
  · simp [hf]
  right
  rw [(P.mul x y he hf).1]
  exact add_le_add hx hy

lemma Model.reg (hx : x ∈ S.sections A) (hn : x ≠ 0) (i : I) :
    0 ≤ (S.flag i).v x + A i := hx.resolve_left hn i

lemma Model.Surface.unit (h : S.Surface) : (1:F) ∈ S.sections S.K := by
  right
  intro i
  rw [(S.flag i).one.1,zero_add]
  exact h.effective i

lemma Model.Surface.constant (h : S.Surface) (c : ℂ) :
    algebraMap ℂ F c ∈ S.sections S.K := by
  right
  intro i
  rw [(S.flag i).vconst,zero_add]
  exact h.effective i

namespace Model

lemma fixed_le (hB : S.fixed B) (hx : x ∈ S.sections S.K) (hn : x ≠ 0) (i : I) :
    B i ≤ (S.flag i).v x + S.K i := (hB.2 i).2 ⟨x,hx,hn,rfl⟩

lemma Surface.fixed_le_K (h : S.Surface) (hB : S.fixed B) : B ≤ S.K := by
  intro i
  simpa only [(S.flag i).one.1,zero_add] using fixed_le hB h.unit one_ne_zero i

lemma Surface.pencil (_h : S.Surface) (hp : 1 < S.pg) (hB : S.fixed B) :
    ∃ f ∈ S.sections S.K, (∀ c : ℂ, f ≠ algebraMap ℂ F c) ∧
      ∀ i ∈ S.K.support, (S.flag i).v f + S.K i = B i := by
  let V := S.sections S.K
  let L := (ℂ ∙ (1:F)).comap V.subtype
  let W := fun i => ((S.flag i).atLeast (B i - S.K i + 1)).comap V.subtype
  have hproper : ∀ U ∈ insert L (S.K.support.image W), U ≠ ⊤ := by
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl|hU
    · intro he
      have hs : V ≤ ℂ ∙ (1:F) := by
        intro f hf
        exact (show (⟨f,hf⟩ : V) ∈ L by rw [he];trivial)
      have := finrank_mono hs
      rw [finrank_span_singleton one_ne_zero] at this
      exact hp.not_ge this
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hU
    intro he
    obtain ⟨x,hx,hn,ho⟩ := (hB.2 i).1
    have hh : x ∈ (S.flag i).atLeast (B i - S.K i + 1) :=
      show (⟨x,hx⟩ : V) ∈ W i by rw [he];trivial
    have := Flag.obey hh hn
    omega
  obtain ⟨v,hv⟩ := exists_notMem_biUnion_proper_subspaces _ hproper
  have nc : ∀ c : ℂ, v.val ≠ algebraMap ℂ F c := by
    intro c hc
    apply hv L (Finset.mem_insert_self _ _)
    exact mem_span_singleton.mpr ⟨c,by rw [Algebra.smul_def,mul_one];exact hc.symm⟩
  refine ⟨v,v.property,nc,?_⟩
  intro i hi
  have hn : v.val ≠ 0 := by simpa using nc 0
  have hh := fixed_le hB v.property hn i
  by_contra he
  exact hv (W i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    (Or.inr (show B i - S.K i + 1 ≤ (S.flag i).v v.val by omega))

lemma avoid_constants (f : F) {U : Set I} (hu : U.Finite) (S : Model F I) :
    ∃ c : ℂ, ∀ i ∈ U, (S.flag i).v (f - algebraMap ℂ F c) ≤ 0 := by
  let bad := fun i => {c : ℂ | 0 < (S.flag i).v (f - algebraMap ℂ F c)}
  have hs (i) : (bad i).Subsingleton := by
    intro c hc d hd
    by_contra hn
    let P := S.flag i
    have hi : f - algebraMap ℂ F c ∈ P.atLeast 1 :=
      Or.inr (Int.add_one_le_of_lt hc)
    have hj : f - algebraMap ℂ F d ∈ P.atLeast 1 :=
      Or.inr (Int.add_one_le_of_lt hd)
    have hm := (P.atLeast 1).sub_mem hj hi
    rw [sub_sub_sub_cancel_left,← map_sub] at hm
    have := Flag.obey hm ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr
      (sub_ne_zero.mpr hn))
    rw [P.vconst] at this
    omega
  obtain ⟨c,hc⟩ := (hu.biUnion (fun i _ => (hs i).finite)).exists_notMem
  exact ⟨c,fun i hi => le_of_not_gt (fun he => hc (Set.mem_biUnion hi he))⟩

lemma Surface.diff_reg (h : S.Surface) {z : F} (hK : S.K i = 0)
    (hx : 0 ≤ (S.flag i).v x) (hz : 0 ≤ (S.flag i).v z) :
    0 ≤ (S.flag i).v (S.bracket x z) := by
  by_cases hn : S.bracket x z = 0
  · rw [hn,(S.flag i).zero]
  have hh := (h.canonical i).2 (show (S.flag i).v (S.bracket x z) ∈ _ from
    ⟨x,z,hx,hz,hn,rfl⟩)
  simpa [hK] using hh

lemma bracket_mul (S : Model F I) (f g z : F) :
    S.bracket (f*g) z = f * S.bracket g z + g * S.bracket f z := by
  simp only [bracket,Derivation.leibniz,smul_eq_mul]
  ring

lemma bracket_sub (S : Model F I) (f z : F) (c : ℂ) :
    S.bracket (f-algebraMap ℂ F c) z = S.bracket f z := by
  simp [bracket]

lemma Surface.simple (h : S.Surface) {z : F} (hK : S.K i = 0)
    (hx : x ≠ 0) (hz : 0 ≤ (S.flag i).v z)
    (hb : S.bracket x z ≠ 0) (hv : (S.flag i).v (S.bracket x z) = 0) :
    (S.flag i).v x ≤ 1 := by
  by_contra! hh
  let P := S.flag i
  obtain ⟨t,ht,ht'⟩ := (S.flag i).uniformizer
  have he : t * (x/t) = x := mul_div_cancel₀ _ ht
  have ht1 := ((S.flag i).mul t (x/t) ht (div_ne_zero hx ht)).1
  rw [he,ht'] at ht1
  have hm : 1 ≤ (S.flag i).v (x/t) := by omega
  have hl : 1 ≤ (S.flag i).v t := ht'.ge
  have ht₂ := (S.flag i).mul_ge hl (h.diff_reg hK (zero_le_one.trans hm) hz)
  have ht₃ := (S.flag i).mul_ge hm (h.diff_reg hK (zero_le_one.trans hl) hz)
  have hn := ((S.flag i).atLeast (1+0)).add_mem ht₂ ht₃
  rw [← bracket_mul,he] at hn
  have := Flag.obey hn hb
  omega

end Model

namespace Model

/-- A member with simple residual components away from the chosen
canonical divisor and the finitely many contracted curves. -/
lemma Surface.general (h : S.Surface) (hp : 1 < S.pg) (hB : S.fixed B) :
    ∃ s : F, s ≠ 0 ∧ ∃ M : Div I, S.meet M = S.meet (S.K-B) ∧
      (∀ i, (S.flag i).v s + S.K i = B i + M i) ∧
      ∀ i ∈ M.support, S.K i = 0 ∧ 0 < S.deg i ∧ M i = 1 := by
  obtain ⟨f,hf,nc,hf'⟩ := h.pencil hp hB
  obtain ⟨z,hz⟩ := h.frame f nc
  have hz' : z ≠ 0 := by
    intro he
    exact hz (by simp [he,bracket])
  obtain ⟨U,_,hu⟩ := h.principal z hz'
  obtain ⟨V,_,hv⟩ := h.principal _ hz
  let T := S.K.support ∪ U.support ∪ V.support
  obtain ⟨c,hc⟩ := avoid_constants f (T.finite_toSet.union h.exceptional) S
  let s := f-algebraMap ℂ F c
  have hs : s ≠ 0 := sub_ne_zero.mpr (nc c)
  have hs' : s ∈ S.sections S.K := (S.sections S.K).sub_mem hf (h.constant c)
  obtain ⟨A,hA,ha⟩ := h.principal _ hs
  let M := S.K - B + A
  have he (i : I) : (S.flag i).v s + S.K i = B i + M i := by
    simp only [M,Finsupp.add_apply,Finsupp.sub_apply,ha]
    omega
  have hpos (i : I) (hi : i ∈ M.support) : 1 ≤ M i := by
    have := Finsupp.mem_support_iff.mp hi
    have := fixed_le hB hs' hs i
    have := he i
    omega
  refine ⟨s,hs,M,by rw [map_add,hA,add_zero],he,?_⟩
  intro i hi
  have hi' := hpos i hi
  have he' := he i
  have h₀ : 0 ≤ S.K i := h.effective i
  have h₁ : 0 ≤ B i := hB.1 i
  have hk : S.K i = 0 := by
    by_contra hn
    have hm := Finsupp.mem_support_iff.mpr hn
    have hh := hf' i hm
    have hl : (S.flag i).v s ≤ 0 :=
      hc i (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
    let a := (S.flag i).v f + 1
    have hx : s ∈ (S.flag i).atLeast a := Or.inr (by unfold a;omega)
    have hy : algebraMap ℂ F c ∈ (S.flag i).atLeast a :=
      Or.inr (by rw [(S.flag i).vconst];unfold a;omega)
    have hu' := ((S.flag i).atLeast a).add_mem hx hy
    rw [show s+algebraMap ℂ F c = f from sub_add_cancel _ _] at hu'
    have hnn : f ≠ 0 := by simpa using nc 0
    have hff := Flag.obey hu' hnn
    unfold a at hff
    omega
  have hn : i ∉ ↑T ∪ {i | S.deg i = 0} := by
    intro hm
    have hh : (S.flag i).v s ≤ 0 := hc _ hm
    omega
  have hd : S.deg i ≠ 0 := fun hd => hn (Or.inr hd)
  have hn₁ : i ∉ U.support := fun h₁ => hn (Or.inl
    (Finset.mem_union_left _ (Finset.mem_union_right _ h₁)))
  have hn₂ : i ∉ V.support := fun h₂ => hn (Or.inl (Finset.mem_union_right _ h₂))
  have hz₁ : (S.flag i).v z = 0 := (hu i).symm.trans (Finsupp.notMem_support_iff.mp hn₁)
  have hz₂ : (S.flag i).v (S.bracket f z) = 0 :=
    (hv i).symm.trans (Finsupp.notMem_support_iff.mp hn₂)
  have hb : S.bracket s z = S.bracket f z := S.bracket_sub _ _ _
  have hl := h.simple hk hs hz₁.ge (by rwa [hb]) (by rwa [hb])
  exact ⟨hk,Nat.pos_of_ne_zero hd,by omega⟩

end Model

/- At one flag, raising the lower bound on the second order by
one imposes at most one linear condition. -/
def Flag.level (P : Flag F) (b : ℤ) : Submodule ℂ F where
  carrier := {x | x = 0 ∨ 0 < P.v x ∨ 0 = P.v x ∧ b ≤ P.w x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases he : x = 0
    · simpa [he] using hy
    by_cases hf : y = 0
    · simpa [hf] using hx
    by_cases ha : x+y = 0
    · exact Or.inl ha
    exact Or.inr (P.lower₂ _ _ he hf ha _ _ (hx.resolve_left he) (hy.resolve_left hf))
  smul_mem' := by
    intro c x hx
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    by_cases he : x = 0
    · exact Or.inl (by simp [he])
    have hh := P.mul _ _ ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hc) he
    right
    rw [Algebra.smul_def,hh.1,hh.2,(P.scalar _ hc).1,(P.scalar _ hc).2,zero_add,zero_add]
    exact hx.resolve_left he

variable {P : Flag F} {a b : ℤ} {V : Submodule ℂ F}

lemma Flag.exact_level (hx : x ∈ P.level b) (ho : x ∉ P.level (b+1)) :
    x ≠ 0 ∧ P.v x = 0 ∧ P.w x = b := by
  have hn : x ≠ 0 := fun he => ho (Or.inl he)
  rcases hx.resolve_left hn with hp|⟨hv,hw⟩
  · exact (ho (Or.inr (Or.inl hp))).elim
  refine ⟨hn,hv.symm,le_antisymm ?_ hw⟩
  by_contra! hh
  exact ho (Or.inr (Or.inr ⟨hv,by omega⟩))

lemma Flag.cut_one (P : Flag F) (V : Submodule ℂ F) [FiniteDimensional ℂ V] (b : ℤ) :
    finrank ℂ (V ⊓ P.level b : Submodule ℂ F) ≤
    finrank ℂ (V ⊓ P.level (b+1) : Submodule ℂ F) + 1 := by
  let U := V ⊓ P.level b
  let W := V ⊓ P.level (b+1)
  have : FiniteDimensional ℂ W := finiteDimensional_of_le (show W ≤ V from inf_le_left)
  by_cases hs : U ≤ W
  · exact (finrank_mono hs).trans (Nat.le_succ _)
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp (show ¬ (U : Set F) ⊆ W from hs)
  obtain ⟨hy₀,hyv,hyw⟩ := exact_level hy.2 (fun he => hn ⟨hy.1,he⟩)
  have hle : U ≤ W ⊔ ℂ ∙ y := by
    intro x hx
    by_cases hh : x ∈ W
    · exact (le_sup_left : W ≤ W ⊔ ℂ ∙ y) hh
    obtain ⟨hx₀,hxv,hxw⟩ := exact_level hx.2 (fun he => hh ⟨hx.1,he⟩)
    obtain ⟨c,hc⟩ := P.cancel x y hx₀ hy₀ (by omega) (by omega)
    refine Submodule.mem_sup.mpr ⟨x-c • y,⟨V.sub_mem hx.1 (V.smul_mem c hy.1),?_⟩,
      c • y,mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩
    rcases hc with hc|hc|⟨hc,hw⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (ℂ ∙ y)
  rw [finrank_span_singleton hy₀] at hsup
  have hl := finrank_mono hle
  change finrank ℂ U ≤ finrank ℂ W + 1
  omega

lemma Flag.cut (P : Flag F) (V : Submodule ℂ F) [FiniteDimensional ℂ V] (b : ℤ) (n : ℕ) :
    finrank ℂ (V ⊓ P.level b : Submodule ℂ F) ≤
    finrank ℂ (V ⊓ P.level (b+n) : Submodule ℂ F) + n := by
  induction n with
  | zero => rw [show b+((0:ℕ):ℤ) = b by omega,add_zero]
  | succ n ih =>
    rw [show b+((n.succ:ℕ):ℤ) = b+n+1 by omega]
    have h := P.cut_one V (b+n)
    omega

lemma Model.Surface.restrict (h : S.Surface) (hk : S.K i = 0)
    (hs : V ≤ S.sections S.K) :
    finrank ℂ V ≤ finrank ℂ (V ⊓ (S.flag i).atLeast 1 : Submodule ℂ F) + (S.deg i+1) := by
  have := h.finite
  have : FiniteDimensional ℂ V := finiteDimensional_of_le hs
  let P := S.flag i
  let occurs := fun b => ∃ f ∈ S.sections S.K, f ≠ 0 ∧ P.v f = 0 ∧ P.w f = b
  have hw : ∀ u v, occurs u → occurs v → u-v ≤ (S.deg i:ℤ) := by
    rintro _ _ ⟨x,hx,hx₀,hxv,rfl⟩ ⟨y,hy,hy₀,hyv,rfl⟩
    have hh := (h.restriction i).1
    unfold width at hh
    specialize hh 1 one_pos
    simp only [one_smul,Nat.cast_one,one_mul,hk,add_zero] at hh
    exact hh x hx y hy hx₀ hy₀ hxv hyv
  have ho : occurs 0 := ⟨1,h.unit,one_ne_zero,P.one⟩
  obtain ⟨b,hb,hb'⟩ := Int.exists_least_of_bdd (P:=occurs)
    ⟨-(S.deg i:ℤ),fun z hz => by have := hw 0 z ho hz;omega⟩ ⟨0,ho⟩
  have hv : V ≤ P.level b := by
    intro x hx
    by_cases he : x = 0
    · exact Or.inl he
    have hh : 0 ≤ P.v x := by simpa [P,hk] using Model.reg (hs hx) he i
    rcases hh.eq_or_lt with hv|hv
    · exact Or.inr (Or.inr ⟨hv,hb' _ ⟨x,hs hx,he,hv.symm,rfl⟩⟩)
    · exact Or.inr (Or.inl hv)
  have hu : V ⊓ P.level (b+↑(S.deg i+1)) ≤ V ⊓ P.atLeast 1 := by
    rintro x ⟨hx,hh⟩
    refine ⟨hx,?_⟩
    rcases hh with he|he|⟨he,hw'⟩
    · exact Or.inl he
    · exact Or.inr (by omega)
    by_cases hn : x = 0
    · exact Or.inl hn
    have := hw _ _ ⟨x,hs hx,hn,he.symm,rfl⟩ hb
    omega
  have : FiniteDimensional ℂ (V ⊓ P.atLeast 1 : Submodule ℂ F) :=
    finiteDimensional_of_le (show V ⊓ P.atLeast 1 ≤ V from inf_le_left)
  have hl := P.cut V b (S.deg i+1)
  rw [inf_eq_left.mpr hv] at hl
  exact hl.trans (Nat.add_le_add_right (finrank_mono hu) _)

namespace Model
variable (S) in
def vanish (T : Finset I) : Submodule ℂ F :=
  S.sections S.K ⊓ ⨅ i ∈ T, (S.flag i).atLeast 1

lemma vanish_insert (S : Model F I) (T : Finset I) (i : I) :
    S.vanish (insert i T) = S.vanish T ⊓ (S.flag i).atLeast 1 := by
  ext x
  simp only [vanish,Submodule.mem_inf,Submodule.mem_iInf,Finset.mem_insert,forall_eq_or_imp]
  tauto

lemma Surface.total (h : S.Surface) (T : Finset I)
    (ht : ∀ i ∈ T, S.K i = 0 ∧ 0 < S.deg i) :
    (S.pg:ℤ) ≤ finrank ℂ (S.vanish T) + 2 * ∑ i ∈ T, (S.deg i:ℤ) := by
  induction T using Finset.induction_on with
  | empty =>
    have he : S.vanish ∅ = S.sections S.K := by simp [vanish]
    rw [he]
    simp [pg]
  | @insert i T hi ih =>
    have hh := ht i (Finset.mem_insert_self _ _)
    have hs := ih (fun _ hx => ht _ (Finset.mem_insert_of_mem hx))
    have hb := h.restrict hh.1 (show S.vanish T ≤ S.sections S.K from inf_le_left)
    rw [vanish_insert,Finset.sum_insert hi]
    omega

lemma Surface.kernel (h : S.Surface) (hB : S.fixed B)
    {s : F} (hs : s ≠ 0) {M : Div I}
    (he : ∀ i, (S.flag i).v s + S.K i = B i + M i)
    (hm : ∀ i ∈ M.support, S.K i = 0 ∧ 0 < S.deg i ∧ M i = 1) :
    finrank ℂ (S.vanish M.support) ≤ 1 := by
  have hl : S.vanish M.support ≤ ℂ ∙ s := by
    intro x hx
    by_cases hn : x = 0
    · simp [hn]
    have hr : ∀ i, 0 ≤ (S.flag i).v (x/s) := by
      intro i
      have hh := ((S.flag i).mul _ _ (div_ne_zero hn hs) hs).1
      rw [div_mul_cancel₀ _ hs] at hh
      have h₀ := he i
      by_cases hi : i ∈ M.support
      · obtain ⟨hk,_,h1⟩ := hm i hi
        have hb : B i ≤ S.K i := h.fixed_le_K hB i
        have hu : x ∈ (S.flag i).atLeast 1 :=
          (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx.2 i) hi
        have := Flag.obey hu hn
        omega
      · have := Finsupp.notMem_support_iff.mp hi
        have := fixed_le hB hx.1 hn i
        omega
    obtain ⟨c,hc⟩ := h.constants _ hr
    exact mem_span_singleton.mpr ⟨c,by rw [Algebra.smul_def,← hc,div_mul_cancel₀ _ hs]⟩
  exact (Submodule.finrank_mono hl).trans (finrank_span_singleton hs).le

theorem Surface.moving (h : S.Surface) (hp : 1 < S.pg) (hB : S.fixed B) :
    (S.pg:ℤ) ≤ 1 + 2 * S.meet (S.K-B) := by
  obtain ⟨s,hs,M,hd,he,hm⟩ := h.general hp hB
  have hk := h.kernel hB hs he hm
  have ht := h.total M.support (fun i hi => ⟨(hm i hi).1,(hm i hi).2.1⟩)
  have hdeg : S.meet M = ∑ i ∈ M.support, (S.deg i:ℤ) := by
    change ∑ i ∈ M.support, M i * (S.deg i:ℤ) = _
    apply Finset.sum_congr rfl
    intro i hi
    rw [(hm i hi).2.2,one_mul]
  omega

end Model

lemma Model.Surface.base (h : S.Surface) : ∃! B, S.fixed B := by
  let T (i : I) : Set ℤ := {m | ∃ f ∈ S.sections S.K, f ≠ 0 ∧ (S.flag i).v f + S.K i = m}
  have hu (i : I) : S.K i ∈ T i :=
    ⟨1,h.unit,one_ne_zero,by rw [(S.flag i).one.1,zero_add]⟩
  have ha (i : I) (m : ℤ) (hm : m ∈ T i) : 0 ≤ m := by
    obtain ⟨f,hf,hn,rfl⟩ := hm
    exact Model.reg hf hn i
  have hm (i : I) : ∃ b, IsLeast (T i) b :=
    Int.exists_least_of_bdd (P:=fun z => z ∈ T i) ⟨0,ha i⟩ ⟨_,hu i⟩
  choose b hb using hm
  have hs : Function.support b ⊆ S.K.support := by
    intro i hi
    have hne : b i ≠ 0 := hi
    have hh := (hb i).2 (hu i)
    have := ha i _ (hb i).1
    exact Finsupp.mem_support_iff.mpr (by omega)
  let B : Div I := Finsupp.ofSupportFinite b (S.K.support.finite_toSet.subset hs)
  refine ⟨B,⟨fun i => ha i _ (hb i).1,hb⟩,?_⟩
  intro C hc
  exact Finsupp.ext (fun i => (hc.2 i).unique (hb i))

theorem estimate :
    ∀ (F I : Type) [Field F] [Algebra ℂ F] (S : Model F I),
    S.Surface → 1 < S.pg →
    (∃! B, S.fixed B) ∧
    ∀ B, S.fixed B →
    let m := S.meet (S.K-B)
    0 < m ∧ (S.pg:ℤ) ≤ 1+2*m ∧
      S.canonicalSquare + 8*(S.q:ℤ) + S.h11 ≤ 20*(m+1) ∧
      S.canonicalSquare ≤ 40*m := by
  intro F I _ _ S h hp
  refine ⟨h.base,?_⟩
  intro B hB m
  have hm : (S.pg:ℤ) ≤ 1+2*m := h.moving hp hB
  unfold Model.canonicalSquare Model.euler Model.signature
  omega

end
end OMA.S_mo_52799

open OMA.S_mo_52799

theorem OMA.solution : type_of% @OMA.S_mo_52799.main := by
  exact estimate
