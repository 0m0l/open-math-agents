import OMAReductions.R_arxiv_2309_16252_R1_H1_R3
import Mathlib

-- Credit: @para1lel

open Set

namespace MarkedTopology

variable {G : Type*} [Group G]

private def validKernel (f : G → Bool) : Prop :=
  f 1 = true ∧
    (∀ a b, (f a = true ∧ f b = true) → f (a * b) = true) ∧
    (∀ a, f a = true → f a⁻¹ = true) ∧
    (∀ a g, f a = true → f (g * a * g⁻¹) = true)

/-- The space of normal subgroups of `G`, represented by their Boolean membership functions. -/
def Kernel (G : Type*) [Group G] := {f : G → Bool // validKernel f}

instance : TopologicalSpace (Kernel G) :=
  inferInstanceAs (TopologicalSpace {f : G → Bool // validKernel f})

instance : T2Space (Kernel G) :=
  inferInstanceAs (T2Space {f : G → Bool // validKernel f})

/-- Recover the subgroup whose characteristic function is `K`. -/
def subgroup (K : Kernel G) : Subgroup G where
  carrier := {a | K.1 a = true}
  one_mem' := K.2.1
  mul_mem' := fun ha hb => K.2.2.1 _ _ ⟨ha, hb⟩
  inv_mem' := K.2.2.2.1 _

instance (K : Kernel G) : (subgroup K).Normal where
  conj_mem := fun a ha g => K.2.2.2.2 a g ha

/-- Interpret a normal subgroup as a point of the kernel space. -/
noncomputable def ofNormal (N : Subgroup G) [N.Normal] : Kernel G := by
  classical
  refine ⟨fun a => decide (a ∈ N), ?_⟩
  simpa only [validKernel, decide_eq_true_eq] using
    (show (1 : G) ∈ N ∧
        (∀ a b : G, (a ∈ N ∧ b ∈ N) → a * b ∈ N) ∧
        (∀ a : G, a ∈ N → a⁻¹ ∈ N) ∧
        (∀ a g : G, a ∈ N → g * a * g⁻¹ ∈ N) from
      ⟨N.one_mem, fun _ _ h => N.mul_mem h.1 h.2, fun _ => N.inv_mem,
        fun a g h => Subgroup.Normal.conj_mem ‹N.Normal› a h g⟩)

@[simp] theorem subgroup_ofNormal (N : Subgroup G) [N.Normal] : subgroup (ofNormal N) = N := by
  classical
  ext a
  change decide (a ∈ N) = true ↔ a ∈ N
  exact Iff.of_eq (@decide_eq_true_eq (a ∈ N) (Classical.propDecidable _))

@[simp] theorem ofNormal_subgroup (K : Kernel G) : ofNormal (subgroup K) = K := by
  apply Subtype.ext
  funext a
  change @decide (a ∈ subgroup K) (Classical.propDecidable _) = K.1 a
  have h : a ∈ subgroup K ↔ K.1 a = true := Iff.rfl
  cases ha : K.1 a <;> simp_all

omit [Group G] in
private theorem isClopen_coordinate (a : G) : IsClopen {f : G → Bool | f a = true} :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply a)

private theorem isClopen_imp {X : Type*} [TopologicalSpace X] {p q : X → Prop}
    (hp : IsClopen {x | p x}) (hq : IsClopen {x | q x}) : IsClopen {x | p x → q x} := by
  classical
  convert hp.compl.union hq using 1
  ext x
  change (p x → q x) ↔ ¬p x ∨ q x
  exact imp_iff_not_or

private theorem isClosed_validKernel : IsClosed {f : G → Bool | validKernel f} := by
  simp only [validKernel, Set.ofPred_and, Set.ofPred_forall]
  refine (isClopen_coordinate (1 : G)).1.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact (isClopen_imp ((isClopen_coordinate a).inter (isClopen_coordinate b))
      (isClopen_coordinate (a * b))).1
  · exact isClosed_iInter fun a =>
      (isClopen_imp (isClopen_coordinate a) (isClopen_coordinate a⁻¹)).1
  · exact isClosed_iInter fun a => isClosed_iInter fun g =>
      (isClopen_imp (isClopen_coordinate a) (isClopen_coordinate (g * a * g⁻¹))).1

instance : CompactSpace (Kernel G) :=
  isCompact_iff_compactSpace.mp isClosed_validKernel.isCompact

/-- Requiring a word to belong to a normal subgroup defines a clopen set. -/
theorem isClopen_mem (a : G) : IsClopen {K : Kernel G | a ∈ subgroup K} :=
  (isClopen_coordinate a).preimage continuous_subtype_val

end MarkedTopology

namespace MarkedWord

/-- A surjective image of a perfect group is perfect. -/
theorem perfect_of_surjective {G H : Type*} [Group G] [Group H]
    {f : G →* H} (hf : Function.Surjective f) (hG : commutator G = ⊤) :
    commutator H = ⊤ := by
  let : Group.IsPerfect G := Group.isPerfect_def.mpr hG
  exact Group.isPerfect_def.mp (Group.IsPerfect.ofSurjective hf)

/-- A quotient of a perfect group by a normal subgroup is perfect. -/
theorem quotient_perfect_of_perfect {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hG : commutator G = ⊤) : commutator (G ⧸ N) = ⊤ :=
  perfect_of_surjective (QuotientGroup.mk'_surjective N) hG

/-- A marked group is perfect exactly when each marked generator has a commutator word
with the same image. -/
theorem perfect_iff_exists_words {m : ℕ} {G : Type*} [Group G]
    (f : FreeGroup (Fin m) →* G) (hf : Function.Surjective f) :
    commutator G = ⊤ ↔
      ∃ w : Fin m → commutator (FreeGroup (Fin m)),
        ∀ i, f (FreeGroup.of i) = f (w i).val := by
  have hmap : (commutator (FreeGroup (Fin m))).map f = commutator G := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, commutator_def]
  constructor
  · intro hG
    have hword (i : Fin m) : ∃ w : commutator (FreeGroup (Fin m)),
        f (FreeGroup.of i) = f w.val := by
      have hi : f (FreeGroup.of i) ∈ (commutator (FreeGroup (Fin m))).map f := by
        rw [hmap, hG]
        exact Subgroup.mem_top _
      obtain ⟨v, hv, heq⟩ := hi
      exact ⟨⟨v, hv⟩, heq.symm⟩
    exact Classical.skolem.mp hword
  · rintro ⟨w, hw⟩
    apply top_unique
    rw [← MonoidHom.range_eq_top.mpr hf, MonoidHom.range_eq_map,
      ← FreeGroup.closure_range_of (Fin m), MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [hw i, ← hmap]
    exact ⟨(w i).val, (w i).property, rfl⟩

/-- A quotient of the free group is perfect exactly when the marked generators agree
with commutator words modulo the normal subgroup. -/
theorem quotient_perfect_iff_exists_words {m : ℕ} (N : Subgroup (FreeGroup (Fin m)))
    [N.Normal] :
    commutator (FreeGroup (Fin m) ⧸ N) = ⊤ ↔
      ∃ w : Fin m → commutator (FreeGroup (Fin m)),
        ∀ i, FreeGroup.of i * (w i).val⁻¹ ∈ N := by
  rw [perfect_iff_exists_words (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)]
  simp only [QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]

end MarkedWord

namespace MarkedCompactCover
open Set Filter Topology

/-- For clopen tests, covering all limits is equivalent to a uniform finite certificate. -/
theorem closure_iff {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : Set X) (U : I → Set X) (hc : ∀ i, IsClopen (U i)) :
    closure s ⊆ ⋃ i, U i ↔ ∃ T : Finset I, s ⊆ ⋃ i ∈ T, U i := by
  constructor
  · intro h
    obtain ⟨T,hT⟩ := isClosed_closure.isCompact.elim_finite_subcover U (fun i => (hc i).2) h
    exact ⟨T,subset_closure.trans hT⟩
  · rintro ⟨T,hT⟩
    have hclosed : IsClosed (⋃ i ∈ T, U i) := T.finite_toSet.isClosed_biUnion (fun i _ => (hc i).1)
    exact (closure_minimal hT hclosed).trans (by intro x hx; obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx; exact mem_iUnion.mpr ⟨i,hi⟩)

/-- Failure supplies a convergent sequence all of whose subsequences have the same bad limit. -/
theorem bad_sequence {X I : Type*} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    (s : Set X) (U : I → Set X) (hc : ∀ i, IsClopen (U i))
    (h : ¬∃ T : Finset I, s ⊆ ⋃ i ∈ T, U i) :
    ∃ a : X, (∀ i, a ∉ U i) ∧ ∃ f : ℕ → X, (∀ n, f n ∈ s) ∧ Tendsto f atTop (𝓝 a) ∧
      ∀ i, ∀ᶠ n in atTop, f n ∉ U i := by
  have h' := fun hC => h ((closure_iff s U hc).mp hC)
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp h'
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp ha
  have hn (i : I) : a ∉ U i := fun hi => ha' (mem_iUnion.mpr ⟨i,hi⟩)
  exact ⟨a,hn,f,hf,ht,fun i => ht.eventually ((hc i).1.isOpen_compl.mem_nhds (hn i))⟩
end MarkedCompactCover

namespace MarkedLocus
open Set Filter Topology MarkedTopology
abbrev F (m : ℕ) := FreeGroup (Fin m)
abbrev Words (m : ℕ) := Fin m → commutator (F m)
abbrev Space (m : ℕ) := Kernel (F m)

def cell {m : ℕ} (w : Words m) : Set (Space m) :=
  ⋂ i, {K | FreeGroup.of i * (w i).val⁻¹ ∈ subgroup K}

theorem cell_clopen {m : ℕ} (w : Words m) : IsClopen (cell w) :=
  isClopen_iInter_of_finite fun i => isClopen_mem (FreeGroup.of i * (w i).val⁻¹)

def perfect {m : ℕ} (K : Space m) : Prop := commutator (F m ⧸ subgroup K) = ⊤

theorem perfect_eq (m : ℕ) : {K : Space m | perfect K} = ⋃ w : Words m, cell w := by
  ext K
  simp only [Set.mem_ofPred_eq,perfect,MarkedWord.quotient_perfect_iff_exists_words,cell,mem_iUnion,mem_iInter]

theorem isOpen_perfect (m : ℕ) : IsOpen {K : Space m | perfect K} := by
  rw [perfect_eq]; exact isOpen_iUnion fun w => (cell_clopen w).2

theorem uniform_iff {m : ℕ} (s : Set (Space m)) :
    (∀ K ∈ closure s, perfect K) ↔ ∃ T : Finset (Words m), ∀ K ∈ s, ∃ w ∈ T, K ∈ cell w := by
  change closure s ⊆ {K | perfect K} ↔ _
  rw [perfect_eq,MarkedCompactCover.closure_iff s cell cell_clopen]
  simp only [Set.subset_def,Set.mem_iUnion,exists_prop]

/-- A fixed finite dictionary with independent word choices can be converted to and from
finitely many simultaneous assignments, without changing the rank. -/
theorem dictionary_iff {m : ℕ} (s : Set (Space m)) :
    (∀ K ∈ closure s, perfect K) ↔ ∃ W : Finset (commutator (F m)), ∀ K ∈ s,
      ∀ i, ∃ w ∈ W, FreeGroup.of i * w.val⁻¹ ∈ subgroup K := by
  classical
  rw [uniform_iff]
  constructor
  · rintro ⟨T,hT⟩
    refine ⟨T.biUnion (fun w => Finset.univ.image w),?_⟩
    intro K hK i
    obtain ⟨w,hw,he⟩ := hT K hK
    exact ⟨w i,Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,mem_iInter.mp he i⟩
  · rintro ⟨W,hW⟩
    let T := Finset.univ.image (fun f : Fin m → W => (fun i => (f i).val : Words m))
    refine ⟨T,?_⟩
    intro K hK
    choose w hw he using hW K hK
    let f : Fin m → W := fun i => ⟨w i,hw i⟩
    exact ⟨w,Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩,mem_iInter.mpr he⟩
end MarkedLocus

namespace MarkedCharacters

variable {G : Type*} [Group G]

/-- A prime character is a surjection to a cyclic group of prime order. -/
def HasPrimeCharacter (G : Type*) [Group G] : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ

private theorem hasPrimeCharacter_of_commGroup (A : Type*) [CommGroup A] [Group.FG A]
    [Nontrivial A] : HasPrimeCharacter A := by
  classical
  obtain ⟨ι, j, _, _, p, hp, e, ⟨equiv⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  let FreePart := j → Multiplicative ℤ
  let TorsionPart := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  rcases isEmpty_or_nonempty j with hj | hj
  · by_cases h : ∃ i, e i ≠ 0
    · obtain ⟨i, hi⟩ := h
      let reduce : Multiplicative (ZMod (p i ^ e i)) →* Multiplicative (ZMod (p i)) :=
        AddMonoidHom.toMultiplicative ((ZMod.castHom (dvd_pow_self (p i) hi) _).toAddMonoidHom)
      have hreduce : Function.Surjective reduce := ZMod.castHom_surjective (dvd_pow_self (p i) hi)
      let project := (Pi.evalMonoidHom (fun k => Multiplicative (ZMod (p k ^ e k))) i).comp
        (MonoidHom.snd FreePart TorsionPart)
      have hproject : Function.Surjective project :=
        (Function.surjective_eval i).comp Prod.snd_surjective
      exact ⟨p i, hp i, reduce.comp (project.comp equiv.toMonoidHom),
        hreduce.comp (hproject.comp equiv.surjective)⟩
    · have he (i : ι) : e i = 0 := not_ne_iff.mp (fun hi => h ⟨i, hi⟩)
      have hsub : Subsingleton A := ⟨fun a b => equiv.injective (Prod.ext
        (funext fun k => (hj.false k).elim)
        (funext fun i => by
          have : Subsingleton (Multiplicative (ZMod (p i ^ e i))) := by
            rw [he i, pow_zero]
            infer_instance
          exact Subsingleton.elim _ _))⟩
      exact (not_subsingleton_iff_nontrivial.mpr ‹Nontrivial A› hsub).elim
  · obtain ⟨j₀⟩ := hj
    let reduce : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
      AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))
    have hreduce : Function.Surjective reduce := ZMod.intCast_surjective
    let project := (Pi.evalMonoidHom (fun _ : j => Multiplicative ℤ) j₀).comp
      (MonoidHom.fst FreePart TorsionPart)
    have hproject : Function.Surjective project :=
      (Function.surjective_eval j₀).comp Prod.fst_surjective
    exact ⟨2, Nat.prime_two, reduce.comp (project.comp equiv.toMonoidHom),
      hreduce.comp (hproject.comp equiv.surjective)⟩

/-- A finitely generated nonperfect group has a cyclic quotient of prime order. -/
theorem exists_prime_character_of_not_isPerfect [Group.FG G] (h : ¬ Group.IsPerfect G) :
    HasPrimeCharacter G := by
  have hsurj : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk'_surjective (commutator G)
  have : Group.FG (Abelianization G) := Group.fg_of_surjective hsurj
  have : Nontrivial (Abelianization G) := not_subsingleton_iff_nontrivial.mp fun hs =>
    h (Group.isPerfect_def.mpr (QuotientGroup.subsingleton_iff.mp hs))
  obtain ⟨p, hp, χ, hχ⟩ := hasPrimeCharacter_of_commGroup (Abelianization G)
  exact ⟨p, hp, χ.comp Abelianization.of, hχ.comp hsurj⟩

/-- A finitely generated group is perfect exactly when it has no prime character. -/
theorem isPerfect_iff_no_prime_character [Group.FG G] :
    Group.IsPerfect G ↔ ¬ HasPrimeCharacter G := by
  constructor
  · intro hG
    rintro ⟨p, hp, χ, hχ⟩
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    have : Group.IsPerfect G := hG
    have : Group.IsPerfect (Multiplicative (ZMod p)) := Group.IsPerfect.ofSurjective hχ
    exact not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial (Multiplicative (ZMod p)))
      Group.IsPerfect.subsingleton_of_isMulCommutative
  · intro h
    by_contra hG
    exact h (exists_prime_character_of_not_isPerfect hG)

/-- Prime characters of a quotient correspond to prime characters upstairs that kill its kernel. -/
theorem quotient_hasPrimeCharacter_iff (N : Subgroup G) [N.Normal] :
    HasPrimeCharacter (G ⧸ N) ↔
      ∃ p : ℕ, p.Prime ∧ ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ ∧ N ≤ χ.ker := by
  constructor
  · rintro ⟨p, hp, χ, hχ⟩
    refine ⟨p, hp, χ.comp (QuotientGroup.mk' N), hχ.comp (QuotientGroup.mk'_surjective N), ?_⟩
    intro x hx
    change χ (QuotientGroup.mk' N x) = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx, map_one]
  · rintro ⟨p, hp, χ, hχ, hN⟩
    refine ⟨p, hp, QuotientGroup.lift N χ hN, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := hχ y
    exact ⟨QuotientGroup.mk' N x, QuotientGroup.lift_mk' N hN x⟩

/-- A marked quotient is perfect exactly when no prime character of the free group kills `N`. -/
theorem quotient_perfect_iff_no_prime_character {m : ℕ} (N : Subgroup (FreeGroup (Fin m)))
    [N.Normal] : commutator (FreeGroup (Fin m) ⧸ N) = ⊤ ↔
      ¬ ∃ p : ℕ, p.Prime ∧ ∃ χ : FreeGroup (Fin m) →* Multiplicative (ZMod p),
        Function.Surjective χ ∧ N ≤ χ.ker := by
  rw [← Group.isPerfect_def, isPerfect_iff_no_prime_character, quotient_hasPrimeCharacter_iff]

end MarkedCharacters

namespace MarkedObstruction
open Set MarkedTopology MarkedLocus

def tests {m : ℕ} (s : Set (Space m)) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ χ : F m →* Multiplicative (ZMod p), Function.Surjective χ →
    ∃ B : Finset (F m), (∀ r ∈ B, χ r ≠ 1) ∧ ∀ K ∈ s, ∃ r ∈ B, r ∈ subgroup K

/-- Each individual character requires only a finite hitting set of relators.
These finite sets may depend on the prime and character. -/
theorem all_limits_iff {m : ℕ} (s : Set (Space m)) : (∀ K ∈ closure s, perfect K) ↔ tests s := by
  classical
  constructor
  · intro h p hp χ hχ
    let I := {r : F m // χ r ≠ 1}
    let U (i : I) : Set (Space m) := {K | i.val ∈ subgroup K}
    have hcover : closure s ⊆ ⋃ i, U i := by
      intro K hK
      have hN : ¬subgroup K ≤ χ.ker := fun hh => (MarkedCharacters.quotient_perfect_iff_no_prime_character _).mp (h K hK) ⟨p,hp,χ,hχ,hh⟩
      obtain ⟨r,hr,hn⟩ := Set.not_subset.mp (show ¬(subgroup K : Set (F m)) ⊆ χ.ker from hN)
      exact mem_iUnion.mpr ⟨⟨r,hn⟩,hr⟩
    obtain ⟨T,hT⟩ := (MarkedCompactCover.closure_iff s U (fun i => isClopen_mem i.val)).mp hcover
    refine ⟨T.image Subtype.val,?_,?_⟩
    · intro r hr; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr; exact i.property
    · intro K hK; obtain ⟨i,hi,hr⟩ := mem_iUnion₂.mp (hT hK)
      exact ⟨i.val,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hr⟩
  · intro h K hK
    apply (MarkedCharacters.quotient_perfect_iff_no_prime_character _).mpr
    rintro ⟨p,hp,χ,hχ,hle⟩
    obtain ⟨B,hB,hhit⟩ := h p hp χ hχ
    let U (r : F m) : Set (Space m) := {L | r ∈ subgroup L}
    have closed : IsClosed (⋃ r ∈ B, U r) := B.finite_toSet.isClosed_biUnion fun r _ => (isClopen_mem r).1
    have sub : s ⊆ ⋃ r ∈ B, U r := by
      intro L hL
      obtain ⟨r,hr,hmem⟩ := hhit L hL
      exact mem_iUnion₂.mpr ⟨r,hr,hmem⟩
    obtain ⟨r,hr,hmem⟩ := mem_iUnion₂.mp (closure_minimal sub closed hK)
    exact hB r hr (hle hmem)

/-- Unbundled form for the canonical finite-dictionary step. -/
theorem dictionary_of_prime_tests {m : ℕ} (S : Set (Subgroup (F m))) (hn : ∀ N ∈ S, N.Normal)
    (h : ∀ p : ℕ, p.Prime → ∀ χ : F m →* Multiplicative (ZMod p), Function.Surjective χ →
      ∃ B : Finset (F m), (∀ r ∈ B, χ r ≠ 1) ∧ ∀ N ∈ S, ∃ r ∈ B, r ∈ N) :
    ∃ W : Finset (commutator (F m)), ∀ N ∈ S, ∀ i, ∃ w ∈ W, FreeGroup.of i * w.val⁻¹ ∈ N := by
  let s : Set (Space m) := {K | subgroup K ∈ S}
  have ht : tests s := by
    intro p hp χ hχ
    obtain ⟨B,hB,hB'⟩ := h p hp χ hχ
    exact ⟨B,hB,fun K hK => hB' (subgroup K) hK⟩
  obtain ⟨W,hW⟩ := (dictionary_iff s).mp ((all_limits_iff s).mpr ht)
  refine ⟨W,?_⟩
  intro N hN
  let _ := hn N hN
  simpa only [subgroup_ofNormal] using hW (ofNormal N) (show ofNormal N ∈ s by simpa only [s,mem_ofPred_eq,subgroup_ofNormal] using hN)
end MarkedObstruction

theorem OMA.solution : OMA.R_arxiv_2309_16252_R1_H1_R3.H2 :=
  fun _ S hn h => MarkedObstruction.dictionary_of_prime_tests S hn h
