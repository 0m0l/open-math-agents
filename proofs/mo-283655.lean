import OMAStatements.S_mo_283655
import Mathlib

-- Credit: @pankajarm

open Monoid

namespace OMA.X162C

open OMA.S_mo_283655

abbrev Fam (A B : Type) : Bool → Type
  | true => A
  | false => B

instance famGroup (A B : Type) [Group A] [Group B] : ∀ b, Group (Fam A B b)
  | true => ‹Group A›
  | false => ‹Group B›

section generic

variable {A B C : Type} [Group A] [Group B] [Group C]

def famHom (fA : C →* A) (fB : C →* B) : ∀ b, C →* Fam A B b
  | true => fA
  | false => fB

def toPfun (fA : C →* A) (fB : C →* B) : A ⊕ B → PushoutI (famHom fA fB)
  | .inl a => PushoutI.of (φ := famHom fA fB) true a
  | .inr b => PushoutI.of (φ := famHom fA fB) false b

lemma of_true_mul (fA : C →* A) (fB : C →* B) (a1 a2 : A) :
    PushoutI.of (φ := famHom fA fB) true (a1 * a2) =
      PushoutI.of (φ := famHom fA fB) true a1 * PushoutI.of (φ := famHom fA fB) true a2 :=
  map_mul _ _ _

lemma of_false_mul (fA : C →* A) (fB : C →* B) (b1 b2 : B) :
    PushoutI.of (φ := famHom fA fB) false (b1 * b2) =
      PushoutI.of (φ := famHom fA fB) false b1 * PushoutI.of (φ := famHom fA fB) false b2 :=
  map_mul _ _ _

lemma of_true_base (fA : C →* A) (fB : C →* B) (c : C) :
    PushoutI.of (φ := famHom fA fB) true (fA c) = PushoutI.base (famHom fA fB) c :=
  PushoutI.of_apply_eq_base (famHom fA fB) true c

lemma of_false_base (fA : C →* A) (fB : C →* B) (c : C) :
    PushoutI.of (φ := famHom fA fB) false (fB c) = PushoutI.base (famHom fA fB) c :=
  PushoutI.of_apply_eq_base (famHom fA fB) false c

def toP (fA : C →* A) (fB : C →* B) : AmalgProd A B C fA fB →* PushoutI (famHom fA fB) :=
  PresentedGroup.toGroup (f := toPfun fA fB) (by
    rintro r (⟨a1, a2, rfl⟩ | ⟨b1, b2, rfl⟩ | ⟨c, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, toPfun]
      group
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, toPfun]
      group
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, toPfun]
      rw [of_true_base fA fB c, of_false_base fA fB c]
      group)

lemma toP_of_inl (fA : C →* A) (fB : C →* B) (a : A) :
    toP fA fB (PresentedGroup.of (.inl a)) = PushoutI.of (φ := famHom fA fB) true a := by
  simp [toP, PresentedGroup.toGroup.of, toPfun]

lemma toP_of_inr (fA : C →* A) (fB : C →* B) (b : B) :
    toP fA fB (PresentedGroup.of (.inr b)) = PushoutI.of (φ := famHom fA fB) false b := by
  simp [toP, PresentedGroup.toGroup.of, toPfun]

lemma rel_mem_inl (fA : C →* A) (fB : C →* B) (a1 a2 : A) :
    (PresentedGroup.of (rels := amalgRels A B C fA fB) (.inl (a1 * a2))) =
      PresentedGroup.of (.inl a1) * PresentedGroup.of (.inl a2) := by
  have h := PresentedGroup.one_of_mem (rels := amalgRels A B C fA fB)
    (x := FreeGroup.of (.inl a1) * FreeGroup.of (.inl a2) * (FreeGroup.of (.inl (a1 * a2)))⁻¹)
    (Or.inl ⟨a1, a2, rfl⟩)
  simp only [map_mul, map_inv] at h
  exact (mul_inv_eq_one.1 h).symm

lemma rel_mem_inr (fA : C →* A) (fB : C →* B) (b1 b2 : B) :
    (PresentedGroup.of (rels := amalgRels A B C fA fB) (.inr (b1 * b2))) =
      PresentedGroup.of (.inr b1) * PresentedGroup.of (.inr b2) := by
  have h := PresentedGroup.one_of_mem (rels := amalgRels A B C fA fB)
    (x := FreeGroup.of (.inr b1) * FreeGroup.of (.inr b2) * (FreeGroup.of (.inr (b1 * b2)))⁻¹)
    (Or.inr (Or.inl ⟨b1, b2, rfl⟩))
  simp only [map_mul, map_inv] at h
  exact (mul_inv_eq_one.1 h).symm

lemma rel_mem_c (fA : C →* A) (fB : C →* B) (c : C) :
    (PresentedGroup.of (rels := amalgRels A B C fA fB) (.inl (fA c))) =
      PresentedGroup.of (.inr (fB c)) := by
  have h := PresentedGroup.one_of_mem (rels := amalgRels A B C fA fB)
    (x := FreeGroup.of (.inl (fA c)) * (FreeGroup.of (.inr (fB c)))⁻¹)
    (Or.inr (Or.inr ⟨c, rfl⟩))
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.1 h

def iA (fA : C →* A) (fB : C →* B) : A →* AmalgProd A B C fA fB :=
  MonoidHom.mk' (fun a => PresentedGroup.of (.inl a)) (rel_mem_inl fA fB)

def iB (fA : C →* A) (fB : C →* B) : B →* AmalgProd A B C fA fB :=
  MonoidHom.mk' (fun b => PresentedGroup.of (.inr b)) (rel_mem_inr fA fB)

lemma iA_apply (fA : C →* A) (fB : C →* B) (a : A) : iA fA fB a = PresentedGroup.of (.inl a) := rfl
lemma iB_apply (fA : C →* A) (fB : C →* B) (b : B) : iB fA fB b = PresentedGroup.of (.inr b) := rfl

def famLift (fA : C →* A) (fB : C →* B) : ∀ b, Fam A B b →* AmalgProd A B C fA fB
  | true => iA fA fB
  | false => iB fA fB

def fromP (fA : C →* A) (fB : C →* B) : PushoutI (famHom fA fB) →* AmalgProd A B C fA fB :=
  PushoutI.lift (famLift fA fB) ((iA fA fB).comp fA) (by
    intro i
    cases i
    · ext c; exact (rel_mem_c fA fB c).symm
    · rfl)

lemma fromP_toP (fA : C →* A) (fB : C →* B) (x : AmalgProd A B C fA fB) :
    fromP fA fB (toP fA fB x) = x := by
  have : (fromP fA fB).comp (toP fA fB) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    rintro (a | b)
    · simp only [MonoidHom.comp_apply, toP_of_inl, fromP, PushoutI.lift_of]; rfl
    · simp only [MonoidHom.comp_apply, toP_of_inr, fromP, PushoutI.lift_of]; rfl
  exact DFunLike.congr_fun this x

lemma toP_injective (fA : C →* A) (fB : C →* B) : Function.Injective (toP fA fB) :=
  Function.LeftInverse.injective (fromP_toP fA fB)

lemma famHom_inj {fA : C →* A} {fB : C →* B} (hA : Function.Injective fA)
    (hB : Function.Injective fB) : ∀ i, Function.Injective (famHom fA fB i)
  | true => hA
  | false => hB

lemma iA_injective {fA : C →* A} {fB : C →* B} (hA : Function.Injective fA)
    (hB : Function.Injective fB) : Function.Injective (iA fA fB) := by
  intro a1 a2 h
  have h2 := congrArg (toP fA fB) h
  rw [iA_apply, iA_apply, toP_of_inl, toP_of_inl] at h2
  exact PushoutI.of_injective (famHom_inj hA hB) true h2

lemma iB_injective {fA : C →* A} {fB : C →* B} (hA : Function.Injective fA)
    (hB : Function.Injective fB) : Function.Injective (iB fA fB) := by
  intro a1 a2 h
  have h2 := congrArg (toP fA fB) h
  rw [iB_apply, iB_apply, toP_of_inr, toP_of_inr] at h2
  exact PushoutI.of_injective (famHom_inj hA hB) false h2

lemma inter_prop {fA : C →* A} {fB : C →* B} (hA : Function.Injective fA)
    (hB : Function.Injective fB) (a : A) (b : B) (h : iA fA fB a = iB fA fB b) :
    ∃ c : C, fA c = a ∧ fB c = b := by
  have h2 := congrArg (toP fA fB) h
  rw [iA_apply, iB_apply, toP_of_inl, toP_of_inr] at h2
  have hmem : PushoutI.of (φ := famHom fA fB) true a ∈
      (PushoutI.of (φ := famHom fA fB) true).range ⊓ (PushoutI.of (φ := famHom fA fB) false).range :=
    ⟨⟨a, rfl⟩, ⟨b, h2.symm⟩⟩
  rw [PushoutI.inf_of_range_eq_base_range (famHom_inj hA hB) (by decide : true ≠ false)] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_, ?_⟩
  · apply PushoutI.of_injective (famHom_inj hA hB) true
    rw [← hc]; exact of_true_base fA fB c
  · apply PushoutI.of_injective (famHom_inj hA hB) false
    rw [← h2, ← hc]; exact of_false_base fA fB c


def amalgLift {K : Type} [Group K] (fA : C →* A) (fB : C →* B) (f : A →* K) (g : B →* K)
    (h : ∀ c, f (fA c) = g (fB c)) : AmalgProd A B C fA fB →* K :=
  PresentedGroup.toGroup (f := Sum.elim f g) (by
    rintro r (⟨a1, a2, rfl⟩ | ⟨b1, b2, rfl⟩ | ⟨c, rfl⟩) <;>
      simp [h])

lemma amalgLift_inl {K : Type} [Group K] (fA : C →* A) (fB : C →* B) (f : A →* K) (g : B →* K)
    (h : ∀ c, f (fA c) = g (fB c)) (a : A) :
    amalgLift fA fB f g h (PresentedGroup.of (.inl a)) = f a := by
  simp [amalgLift, PresentedGroup.toGroup.of]

lemma amalgLift_inr {K : Type} [Group K] (fA : C →* A) (fB : C →* B) (f : A →* K) (g : B →* K)
    (h : ∀ c, f (fA c) = g (fB c)) (b : B) :
    amalgLift fA fB f g h (PresentedGroup.of (.inr b)) = g b := by
  simp [amalgLift, PresentedGroup.toGroup.of]

end generic

section pushoutgen

variable {ι : Type} {G G' : ι → Type} [∀ i, Group (G i)] [∀ i, Group (G' i)]
  {H H' : Type} [Group H] [Group H']

lemma compl_one {φ : ∀ i, H →* G i} (d : PushoutI.NormalWord.Transversal φ) {i : ι} {g : G i}
    (h1 : g ∈ (φ i).range) (h2 : g ∈ d.set i) : g = 1 := by
  have hinj := (d.compl i).1
  have e := @hinj (⟨g, h1⟩, ⟨1, d.one_mem i⟩) (⟨1, one_mem _⟩, ⟨g, h2⟩) (by simp)
  have := congrArg (fun x => (x.1 : G i)) e
  simpa using this

def mapWord (ψ : ∀ i, G i →* G' i) (hψ : ∀ i, Function.Injective (ψ i))
    (w : CoprodI.Word G) : CoprodI.Word G' where
  toList := w.toList.map (fun l => ⟨l.1, ψ l.1 l.2⟩)
  ne_one := by
    intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    intro h
    apply w.ne_one l0 hl0
    apply hψ l0.1
    simpa using h
  chain_ne := by
    rw [List.isChain_map]
    exact w.chain_ne

lemma pushout_map_inj {φ : ∀ i, H →* G i} {φ' : ∀ i, H' →* G' i}
    (hφ : ∀ i, Function.Injective (φ i)) (hφ' : ∀ i, Function.Injective (φ' i))
    (ψ : ∀ i, G i →* G' i) (hψ : ∀ i, Function.Injective (ψ i))
    (θ : H →* H') (hθ : Function.Injective θ)
    (hred : ∀ i g, ψ i g ∈ (φ' i).range → g ∈ (φ i).range)
    (Θ : PushoutI φ →* PushoutI φ')
    (hΘ : ∀ i g, Θ (PushoutI.of i g) = PushoutI.of i (ψ i g))
    (hΘb : ∀ h, Θ (PushoutI.base φ h) = PushoutI.base φ' (θ h)) :
    Function.Injective Θ := by
  classical
  rw [injective_iff_map_eq_one]
  intro y hy
  obtain ⟨d⟩ := PushoutI.NormalWord.transversal_nonempty φ hφ
  set w : PushoutI.NormalWord d := y • PushoutI.NormalWord.empty with hwdef
  have hyw : y = w.prod := by
    rw [hwdef, PushoutI.NormalWord.prod_smul, PushoutI.NormalWord.prod_empty, mul_one]
  have hprod : Θ (PushoutI.ofCoprodI w.toWord.prod) =
      PushoutI.ofCoprodI (mapWord ψ hψ w.toWord).prod := by
    simp only [CoprodI.Word.prod, mapWord, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l _
    simp [PushoutI.ofCoprodI_of, hΘ]
  have hred' : PushoutI.Reduced φ' (mapWord ψ hψ w.toWord) := by
    intro g hg hmem
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hg
    have h1 := hred _ _ hmem
    have h2 := w.normalized l0.1 l0.2 hl0
    exact w.ne_one l0 hl0 (compl_one d h1 h2)
  have hy2 : Θ y = PushoutI.base φ' (θ w.head) *
      PushoutI.ofCoprodI (mapWord ψ hψ w.toWord).prod := by
    rw [hyw, PushoutI.NormalWord.prod, map_mul, hΘb, hprod]
  rw [hy2] at hy
  have hmem : PushoutI.ofCoprodI (mapWord ψ hψ w.toWord).prod ∈ (PushoutI.base φ').range := by
    refine ⟨θ w.head⁻¹, ?_⟩
    rw [map_inv, map_inv]
    exact (eq_inv_of_mul_eq_one_right hy).symm
  have hempty := hred'.eq_empty_of_mem_range hφ' hmem
  have hnil : w.toList = [] := by
    have := congrArg CoprodI.Word.toList hempty
    simpa [mapWord, CoprodI.Word.empty] using this
  have hw1 : w.toWord.prod = 1 := by simp [CoprodI.Word.prod, hnil]
  have hw1' : (mapWord ψ hψ w.toWord).prod = 1 := by
    rw [hempty]; simp [CoprodI.Word.prod, CoprodI.Word.empty]
  rw [hw1', map_one, mul_one] at hy
  have hh : w.head = 1 := hθ (by
    rw [map_one]; exact PushoutI.base_injective hφ' (by rw [hy, map_one]))
  rw [hyw, PushoutI.NormalWord.prod, hw1, hh]
  simp

end pushoutgen

section amalgmap

variable {A' B' F K M D : Type} [Group A'] [Group B'] [Group F] [Group K] [Group M] [Group D]

def famPsi (a : A' →* K) (b : B' →* M) : ∀ i, Fam A' B' i →* Fam K M i
  | true => a
  | false => b

lemma amalg_map_inj (fA : F →* A') (fB : F →* B') (fK : D →* K) (fM : D →* M)
    (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (hfK : Function.Injective fK) (hfM : Function.Injective fM)
    (a : A' →* K) (b : B' →* M) (ha : Function.Injective a) (hb : Function.Injective b)
    (θ : F →* D) (hθ : Function.Injective θ)
    (hca : ∀ c, a (fA c) = fK (θ c)) (hcb : ∀ c, b (fB c) = fM (θ c))
    (hra : ∀ x d, a x = fK d → ∃ c, fA c = x) (hrb : ∀ y d, b y = fM d → ∃ c, fB c = y)
    (Λ : AmalgProd A' B' F fA fB →* AmalgProd K M D fK fM)
    (hΛa : ∀ x, Λ (PresentedGroup.of (.inl x)) = PresentedGroup.of (.inl (a x)))
    (hΛb : ∀ y, Λ (PresentedGroup.of (.inr y)) = PresentedGroup.of (.inr (b y))) :
    Function.Injective Λ := by
  let Θ : PushoutI (famHom fA fB) →* PushoutI (famHom fK fM) :=
    PushoutI.lift (fun i => (PushoutI.of (φ := famHom fK fM) i).comp (famPsi a b i))
      ((PushoutI.base (famHom fK fM)).comp θ) (by
        intro i
        cases i
        · ext c
          show PushoutI.of (φ := famHom fK fM) false (b (fB c)) = PushoutI.base (famHom fK fM) (θ c)
          rw [hcb, of_false_base]
        · ext c
          show PushoutI.of (φ := famHom fK fM) true (a (fA c)) = PushoutI.base (famHom fK fM) (θ c)
          rw [hca, of_true_base])
  have hΘinj : Function.Injective Θ := by
    refine pushout_map_inj (famHom_inj hfA hfB) (famHom_inj hfK hfM) (famPsi a b)
      (by intro i; cases i; exacts [hb, ha]) θ hθ ?_ Θ ?_ ?_
    · intro i g hg
      cases i
      · obtain ⟨d, hd⟩ := hg
        obtain ⟨c, hc⟩ := hrb g d hd.symm
        exact ⟨c, hc⟩
      · obtain ⟨d, hd⟩ := hg
        obtain ⟨c, hc⟩ := hra g d hd.symm
        exact ⟨c, hc⟩
    · intro i g
      simp only [Θ, PushoutI.lift_of, MonoidHom.comp_apply]
    · intro h
      simp only [Θ, PushoutI.lift_base, MonoidHom.comp_apply]
  have hcomm : (toP fK fM).comp Λ = Θ.comp (toP fA fB) := by
    apply PresentedGroup.ext
    rintro (x | y)
    · simp only [MonoidHom.comp_apply, hΛa, toP_of_inl, Θ, PushoutI.lift_of]
      rfl
    · simp only [MonoidHom.comp_apply, hΛb, toP_of_inr, Θ, PushoutI.lift_of]
      rfl
  intro x y hxy
  apply toP_injective fA fB
  apply hΘinj
  have h1 := DFunLike.congr_fun hcomm x
  have h2 := DFunLike.congr_fun hcomm y
  simp only [MonoidHom.comp_apply] at h1 h2
  rw [← h1, ← h2, hxy]

end amalgmap

section alt

variable {A B C : Type} [Group A] [Group B] [Group C]

def letter : A ⊕ B → Σ i, Fam A B i
  | .inl a => ⟨true, a⟩
  | .inr b => ⟨false, b⟩

def Good (fA : C →* A) (fB : C →* B) : A ⊕ B → Prop
  | .inl a => ∀ c, fA c ≠ a
  | .inr b => ∀ c, fB c ≠ b

lemma alt_props (fA : C →* A) (fB : C →* B) : ∀ w : List (A ⊕ B), IsAlternating fA fB w →
    (∀ x ∈ w, Good fA fB x) ∧ w.IsChain (fun x y => (letter x).1 ≠ (letter y).1)
  | [], _ => ⟨by simp, List.IsChain.nil⟩
  | [.inl a], h => ⟨fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact h,
      List.IsChain.singleton _⟩
  | [.inr b], h => ⟨fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact h,
      List.IsChain.singleton _⟩
  | .inl a :: .inr b :: rest, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨g, c⟩ := alt_props fA fB (.inr b :: rest) h2
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact g x hx
    · exact List.IsChain.cons_cons (by simp [letter]) c
  | .inr b :: .inl a :: rest, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨g, c⟩ := alt_props fA fB (.inl a :: rest) h2
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact g x hx
    · exact List.IsChain.cons_cons (by simp [letter]) c
  | .inl _ :: .inl _ :: _, h => h.elim
  | .inr _ :: .inr _ :: _, h => h.elim

lemma alt_nontrivial {fA : C →* A} {fB : C →* B} (hA : Function.Injective fA)
    (hB : Function.Injective fB) (w : List (A ⊕ B)) (hw : w ≠ []) (halt : IsAlternating fA fB w) :
    evalAmalgWord fA fB w ≠ 1 := by
  obtain ⟨hg, hc⟩ := alt_props fA fB w halt
  let W : CoprodI.Word (Fam A B) :=
    { toList := w.map letter
      ne_one := by
        intro l hl
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
        have := hg x hx
        cases x with
        | inl a => intro h; exact this 1 (by rw [map_one]; exact h.symm)
        | inr b => intro h; exact this 1 (by rw [map_one]; exact h.symm)
      chain_ne := by
        rw [List.isChain_map]
        exact hc }
  have hred : PushoutI.Reduced (famHom fA fB) W := by
    intro l hl hmem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    have := hg x hx
    cases x with
    | inl a => obtain ⟨c, hc⟩ := hmem; exact this c hc
    | inr b => obtain ⟨c, hc⟩ := hmem; exact this c hc
  have heval : toP fA fB (evalAmalgWord fA fB w) = PushoutI.ofCoprodI W.prod := by
    simp only [evalAmalgWord, CoprodI.Word.prod, W, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    cases x with
    | inl a =>
      simp only [Function.comp_apply, toP_of_inl, letter]
      exact (PushoutI.ofCoprodI_of (φ := famHom fA fB) true a).symm
    | inr b =>
      simp only [Function.comp_apply, toP_of_inr, letter]
      exact (PushoutI.ofCoprodI_of (φ := famHom fA fB) false b).symm
  intro h1
  rw [h1, map_one] at heval
  have hmem : PushoutI.ofCoprodI W.prod ∈ (PushoutI.base (famHom fA fB)).range :=
    ⟨1, by rw [map_one, heval]⟩
  have := hred.eq_empty_of_mem_range (famHom_inj hA hB) hmem
  have h2 := congrArg CoprodI.Word.toList this
  simp [W, CoprodI.Word.empty] at h2
  exact hw h2

end alt

section part3

def S1 : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = Equiv.swap 0 1}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [Equiv.swap_mul_self]
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp [Equiv.swap_inv]

def S2 : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = Equiv.swap 0 2}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [Equiv.swap_mul_self]
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp [Equiv.swap_inv]

lemma part3_holds : ∃ (G₀ EL ER F : Type) (_ : Group G₀) (_ : Group EL) (_ : Group ER) (_ : Group F)
      (γL : F →* EL) (γR : F →* ER) (βL : EL →* G₀) (αR : ER →* G₀)
      (ψ : AmalgProd EL ER F γL γR →* G₀),
      Function.Injective γL ∧ Function.Injective γR ∧
      Function.Injective βL ∧ Function.Injective αR ∧
      (∀ x : F, βL (γL x) = αR (γR x)) ∧
      (∀ (a : EL) (b : ER), βL a = αR b → ∃ x : F, γL x = a ∧ γR x = b) ∧
      (∀ a : EL, ψ (PresentedGroup.of (.inl a)) = βL a) ∧
      (∀ b : ER, ψ (PresentedGroup.of (.inr b)) = αR b) ∧
      ¬ Function.Injective ψ := by
  have hγ : ∀ x : Unit, (S1.subtype) ((1 : Unit →* S1) x) = (S2.subtype) ((1 : Unit →* S2) x) := by
    intro x; simp
  refine ⟨Equiv.Perm (Fin 3), S1, S2, Unit, inferInstance, inferInstance, inferInstance,
    inferInstance, 1, 1, S1.subtype, S2.subtype,
    amalgLift (1 : Unit →* S1) (1 : Unit →* S2) S1.subtype S2.subtype hγ,
    fun x y _ => Subsingleton.elim x y, fun x y _ => Subsingleton.elim x y,
    Subtype.val_injective, Subtype.val_injective, hγ, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [Subgroup.coe_subtype] at hab
    subst hab
    rcases ha with rfl | rfl
    · exact ⟨(), Subtype.ext rfl, Subtype.ext rfl⟩
    · rcases hb with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · intro a; exact amalgLift_inl _ _ _ _ _ a
  · intro b; exact amalgLift_inr _ _ _ _ _ b
  · intro hinj
    set s1 : S1 := ⟨Equiv.swap 0 1, Or.inr rfl⟩
    set s2 : S2 := ⟨Equiv.swap 0 2, Or.inr rfl⟩
    have h1 : ∀ c : Unit, (1 : Unit →* S1) c ≠ s1 := by
      intro c h
      have := congrArg Subtype.val h
      simp [s1] at this
      exact absurd this (by decide)
    have h2 : ∀ c : Unit, (1 : Unit →* S2) c ≠ s2 := by
      intro c h
      have := congrArg Subtype.val h
      simp [s2] at this
      exact absurd this (by decide)
    have halt : IsAlternating (1 : Unit →* S1) (1 : Unit →* S2)
        [.inl s1, .inr s2, .inl s1, .inr s2, .inl s1, .inr s2] :=
      ⟨h1, h2, h1, h2, h1, h2⟩
    have hne := alt_nontrivial (fun x y _ => Subsingleton.elim x y)
      (fun x y _ => Subsingleton.elim x y) _ (by simp) halt
    apply hne
    apply hinj
    simp only [evalAmalgWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      map_mul, map_one, amalgLift_inl, amalgLift_inr]
    simp only [Subgroup.coe_subtype, s1, s2]
    decide

end part3

section arcs

variable {n : ℕ} {F : Type} [Group F] {E : Fin n → Type} [∀ i, Group (E i)]
  {G : Fin n → Type} [∀ i, Group (G i)]

def castG (G : Fin n → Type) [∀ i, Group (G i)] {i t : Fin n} (h : i = t) : G i →* G t := by
  subst h; exact MonoidHom.id _

lemma castG_apply (G : Fin n → Type) [∀ i, Group (G i)] {i t : Fin n} (h : i = t) (x : G i) :
    castG G h x = cast (congrArg G h) x := by
  subst h; rfl

lemma castG_inj (G : Fin n → Type) [∀ i, Group (G i)] {i t : Fin n} (h : i = t) :
    Function.Injective (castG G h) := by
  subst h; exact fun x y hxy => hxy

lemma inter' (P : PolygonOfGroups n F E G) (i t : Fin n) (h : finNext i = t) (a : E i) (b : E t)
    (hab : cast (congrArg G h) (P.β i a) = P.α t b) : ∃ x, P.γ i x = a ∧ P.γ t x = b := by
  subst h; exact P.inter i a b hab

lemma comm' (P : PolygonOfGroups n F E G) (i t : Fin n) (h : finNext i = t) (x : F) :
    cast (congrArg G h) (P.β i (P.γ i x)) = P.α t (P.γ t x) := by
  subst h; exact P.comm i x

lemma finNext_shift (p : Fin n) (j : ℕ) : finNext (finShift p (j + 1)) = finShift p (j + 1 + 1) := by
  ext
  simp only [finNext, finShift]
  rw [Nat.mod_add_mod, Nat.add_assoc]

def arcOf (P : PolygonOfGroups n F E G) (p : Fin n) {k : ℕ} (j : Fin k) :
    G (finShift p (j.1 + 1)) →* ArcFundGroup P p k :=
  MonoidHom.mk' (fun g => PresentedGroup.of ⟨j, g⟩) (by
    intro g1 g2
    have h := PresentedGroup.one_of_mem (rels := arcRels P p k)
      (x := FreeGroup.of ⟨j, g1⟩ * FreeGroup.of ⟨j, g2⟩ * (FreeGroup.of ⟨j, g1 * g2⟩)⁻¹)
      (Or.inl ⟨j, g1, g2, rfl⟩)
    simp only [map_mul, map_inv] at h
    exact (mul_inv_eq_one.1 h).symm)

lemma arcOf_apply (P : PolygonOfGroups n F E G) (p : Fin n) {k : ℕ} (j : Fin k)
    (g : G (finShift p (j.1 + 1))) : arcOf P p j g = PresentedGroup.of ⟨j, g⟩ := rfl

lemma arc_rel (P : PolygonOfGroups n F E G) (p : Fin n) {k : ℕ} (j : Fin k) (hj : j.1 + 1 < k)
    (e : E (finShift p (j.1 + 1))) :
    (PresentedGroup.of ⟨j, P.α _ e⟩ : ArcFundGroup P p k) =
      PresentedGroup.of ⟨⟨j.1 + 1, hj⟩, castG G (finNext_shift p j.1) (P.β _ e)⟩ := by
  have h := PresentedGroup.one_of_mem (rels := arcRels P p k)
    (x := FreeGroup.of ⟨j, P.α _ e⟩ * (FreeGroup.of ⟨⟨j.1 + 1, hj⟩,
      cast (congrArg G (finNext_shift p j.1)) (P.β _ e)⟩)⁻¹)
    (Or.inr ⟨j, hj, e, rfl⟩)
  simp only [map_mul, map_inv] at h
  rw [castG_apply]
  exact mul_inv_eq_one.1 h

lemma arc_chain (P : PolygonOfGroups n F E G) (p : Fin n) (k : ℕ) (c : F) :
    ∀ (i : ℕ) (hi : i < k), (PresentedGroup.of ⟨⟨0, by omega⟩, P.β p (P.γ p c)⟩ : ArcFundGroup P p k) =
      PresentedGroup.of ⟨⟨i, hi⟩, P.α _ (P.γ (finShift p (i + 1)) c)⟩
  | 0, hi => by
    have := P.comm p c
    rw [this]; rfl
  | i + 1, hi => by
    rw [arc_chain P p k c i (by omega), arc_rel P p ⟨i, by omega⟩ hi, castG_apply,
      comm' P _ _ (finNext_shift p i)]


lemma arcOf_mul_rel (P : PolygonOfGroups n F E G) (p : Fin n) {k : ℕ} (j : Fin k)
    (g1 g2 : G (finShift p (j.1 + 1))) :
    (PresentedGroup.of ⟨j, g1⟩ : ArcFundGroup P p k) * PresentedGroup.of ⟨j, g2⟩ *
      (PresentedGroup.of ⟨j, g1 * g2⟩)⁻¹ = 1 := by
  rw [← arcOf_apply, ← arcOf_apply, ← arcOf_apply, map_mul]; group

def fE (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) :
    E (finShift p (m + 1)) →* ArcFundGroup P p (m + 1) :=
  (arcOf P p (⟨m, by omega⟩ : Fin (m + 1))).comp (P.α _)

def gE (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) :
    E (finShift p (m + 1)) →* G (finShift p (m + 1 + 1)) :=
  (castG G (finNext_shift p m)).comp (P.β _)

def emb (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) :
    ArcFundGroup P p (m + 1) →* ArcFundGroup P p (m + 2) :=
  PresentedGroup.toGroup (f := fun x => (PresentedGroup.of ⟨⟨x.1.1, by omega⟩, x.2⟩ :
      ArcFundGroup P p (m + 2))) (by
    rintro r (⟨j, g1, g2, rfl⟩ | ⟨j, hj, e, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      exact arcOf_mul_rel P p (⟨j.1, by omega⟩ : Fin (m + 2)) g1 g2
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      have := arc_rel P p (⟨j.1, by omega⟩ : Fin (m + 2)) (by simp; omega) e
      rw [castG_apply] at this
      exact this)

lemma emb_of (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) (j : Fin (m + 1))
    (x : G (finShift p (j.1 + 1))) :
    emb P p m (PresentedGroup.of ⟨j, x⟩) = PresentedGroup.of ⟨⟨j.1, by omega⟩, x⟩ := by
  simp [emb, PresentedGroup.toGroup.of]

def Bw (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) :
    AmalgProd (ArcFundGroup P p (m + 1)) (G (finShift p (m + 1 + 1))) (E (finShift p (m + 1)))
      (fE P p m) (gE P p m) →* ArcFundGroup P p (m + 2) :=
  amalgLift (fE P p m) (gE P p m) (emb P p m) (arcOf P p (⟨m + 1, by omega⟩ : Fin (m + 2))) (by
    intro c
    simp only [fE, gE, MonoidHom.comp_apply, arcOf_apply, emb_of]
    exact arc_rel P p (⟨m, by omega⟩ : Fin (m + 2)) (by simp) c)

lemma hidx (p : Fin n) (m : ℕ) (j : Fin (m + 2)) (h : ¬ j.1 < m + 1) :
    finShift p (j.1 + 1) = finShift p (m + 1 + 1) := by
  have : j.1 = m + 1 := by omega
  rw [this]

def fwGen (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) :
    (Σ j : Fin (m + 2), G (finShift p (j.1 + 1))) →
      AmalgProd (ArcFundGroup P p (m + 1)) (G (finShift p (m + 1 + 1))) (E (finShift p (m + 1)))
        (fE P p m) (gE P p m)
  | ⟨j, x⟩ => if h : j.1 < m + 1 then PresentedGroup.of (.inl (PresentedGroup.of ⟨⟨j.1, h⟩, x⟩))
      else PresentedGroup.of (.inr (castG G (hidx p m j h) x))

def Fw (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) :
    ArcFundGroup P p (m + 2) →*
      AmalgProd (ArcFundGroup P p (m + 1)) (G (finShift p (m + 1 + 1))) (E (finShift p (m + 1)))
        (fE P p m) (gE P p m) :=
  PresentedGroup.toGroup (f := fwGen P p m) (by
    rintro r (⟨j, g1, g2, rfl⟩ | ⟨j, hj, e, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, fwGen]
      split_ifs with h
      · rw [← iA_apply, ← iA_apply, ← iA_apply, ← arcOf_apply, ← arcOf_apply, ← arcOf_apply,
          map_mul, map_mul]
        group
      · rw [← iB_apply, ← iB_apply, ← iB_apply]
        simp only [map_mul]
        group
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, fwGen]
      rw [mul_inv_eq_one]
      by_cases h1 : j.1 + 1 < m + 1
      · rw [dif_pos (by omega), dif_pos h1]
        congr 2
        have := arc_rel P p (⟨j.1, by omega⟩ : Fin (m + 1)) h1 e
        rw [castG_apply] at this
        exact this
      · rw [dif_pos (by omega), dif_neg h1]
        obtain ⟨jv, hjv⟩ := j
        simp only at h1 hj e ⊢
        have : jv = m := by omega
        subst jv
        have := rel_mem_c (fE P p m) (gE P p m) e
        convert this using 3
        · rfl
        · simp only [gE, MonoidHom.comp_apply, castG_apply, cast_cast])

lemma Fw_Bw (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) (x) :
    Fw P p m (Bw P p m x) = x := by
  have : (Fw P p m).comp (Bw P p m) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    rintro (y | y)
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Bw, amalgLift_inl]
      have h2 : (Fw P p m).comp (emb P p m) = iA _ _ := by
        apply PresentedGroup.ext
        rintro ⟨j, x⟩
        simp only [MonoidHom.comp_apply, emb_of, Fw, PresentedGroup.toGroup.of, fwGen,
          dif_pos j.2]
        rfl
      exact DFunLike.congr_fun h2 y
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Bw, amalgLift_inr, arcOf_apply, Fw,
        PresentedGroup.toGroup.of, fwGen]
      rw [dif_neg (by simp)]
      simp only [castG_apply, cast_eq]
  exact DFunLike.congr_fun this x

lemma Bw_inj (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) : Function.Injective (Bw P p m) :=
  Function.LeftInverse.injective (Fw_Bw P p m)


def ret1 (P : PolygonOfGroups n F E G) (p : Fin n) : ArcFundGroup P p 1 →* G (finShift p (0 + 1)) :=
  PresentedGroup.toGroup (f := fun x => castG G (by rw [show x.1.1 = 0 by omega]) x.2) (by
    rintro r (⟨j, g1, g2, rfl⟩ | ⟨j, hj, e, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      group
    · exact absurd hj (by omega))

lemma V0 (P : PolygonOfGroups n F E G) (p : Fin n) (j : Fin 1) :
    Function.Injective (arcOf P p j) := by
  intro x y hxy
  have h := congrArg (ret1 P p) hxy
  simp only [arcOf_apply, ret1, PresentedGroup.toGroup.of] at h
  exact castG_inj G _ h

def Bd (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) :
    AmalgProd (E p) (E (finShift p (m + 1))) F (P.γ p) (P.γ (finShift p (m + 1))) →*
      ArcFundGroup P p (m + 1) :=
  amalgLift _ _ ((arcOf P p (⟨0, by omega⟩ : Fin (m + 1))).comp (P.β p))
    ((arcOf P p (⟨m, by omega⟩ : Fin (m + 1))).comp (P.α _)) (by
      intro c
      simp only [MonoidHom.comp_apply, arcOf_apply]
      exact arc_chain P p (m + 1) c m (by omega))

lemma Bd_inl (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) (a : E p) :
    Bd P p m (PresentedGroup.of (.inl a)) = PresentedGroup.of ⟨⟨0, by omega⟩, P.β p a⟩ := by
  simp only [Bd, amalgLift_inl]; rfl

lemma Bd_inr (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) (b : E (finShift p (m + 1))) :
    Bd P p m (PresentedGroup.of (.inr b)) = PresentedGroup.of ⟨⟨m, by omega⟩, P.α _ b⟩ := by
  simp only [Bd, amalgLift_inr]; rfl

def VProp (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) : Prop :=
  ∀ j : Fin (m + 1), Function.Injective (arcOf P p j)

def IProp (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) : Prop :=
  ∀ (a : E p) (e : E (finShift p (m + 1))),
    (PresentedGroup.of ⟨⟨0, by omega⟩, P.β p a⟩ : ArcFundGroup P p (m + 1)) =
      PresentedGroup.of ⟨⟨m, by omega⟩, P.α _ e⟩ → ∃ x, P.γ p x = a ∧ P.γ _ x = e

lemma fE_inj (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) (hV : VProp P p m) :
    Function.Injective (fE P p m) :=
  (hV _).comp (P.α_inj _)

lemma gE_inj (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) :
    Function.Injective (gE P p m) :=
  (castG_inj G _).comp (P.β_inj _)

lemma Bd_inj (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) (hV : VProp P p m)
    (hI : IProp P p m) : Function.Injective (Bd P p (m + 1)) := by
  set a' : E p →* ArcFundGroup P p (m + 1) := (arcOf P p (⟨0, by omega⟩ : Fin (m + 1))).comp (P.β p)
  have hca : ∀ c, a' (P.γ p c) = fE P p m (P.γ (finShift p (m + 1)) c) := by
    intro c
    simp only [a', fE, MonoidHom.comp_apply, arcOf_apply]
    exact arc_chain P p (m + 1) c m (by omega)
  have hcb : ∀ c, P.α (finShift p (m + 1 + 1)) (P.γ (finShift p (m + 1 + 1)) c) =
      gE P p m (P.γ (finShift p (m + 1)) c) := by
    intro c
    simp only [gE, MonoidHom.comp_apply, castG_apply]
    exact (comm' P _ _ (finNext_shift p m) c).symm
  let Λ := amalgLift (P.γ p) (P.γ (finShift p (m + 1 + 1)))
    ((iA (fE P p m) (gE P p m)).comp a') ((iB (fE P p m) (gE P p m)).comp (P.α _)) (by
      intro c
      simp only [MonoidHom.comp_apply, iA_apply, iB_apply]
      rw [hca, hcb]
      exact rel_mem_c _ _ _)
  have hΛ : Function.Injective Λ := by
    refine amalg_map_inj (P.γ p) (P.γ (finShift p (m + 1 + 1))) (fE P p m) (gE P p m)
      (P.γ_inj _) (P.γ_inj _) (fE_inj P p m hV) (gE_inj P p m) a' (P.α _)
      ((hV _).comp (P.β_inj _)) (P.α_inj _) (P.γ _) (P.γ_inj _) hca hcb ?_ ?_ Λ ?_ ?_
    · intro x d hxd
      obtain ⟨c, hc, _⟩ := hI x d hxd
      exact ⟨c, hc⟩
    · intro y d hyd
      simp only [gE, MonoidHom.comp_apply, castG_apply] at hyd
      obtain ⟨c, _, hc⟩ := inter' P _ _ (finNext_shift p m) d y hyd.symm
      exact ⟨c, hc⟩
    · intro x; exact amalgLift_inl _ _ _ _ _ x
    · intro y; exact amalgLift_inr _ _ _ _ _ y
  have heq : Bd P p (m + 1) = (Bw P p m).comp Λ := by
    apply PresentedGroup.ext
    rintro (a | b)
    · rw [Bd_inl, MonoidHom.comp_apply]
      simp only [Λ, amalgLift_inl, MonoidHom.comp_apply, iA_apply, Bw, a']
      rw [show ((arcOf P p (⟨0, by omega⟩ : Fin (m + 1))).comp (P.β p)) a =
        PresentedGroup.of ⟨⟨0, by omega⟩, P.β p a⟩ from rfl]
      exact (emb_of P p m ⟨0, by omega⟩ (P.β p a)).symm
    · rw [Bd_inr, MonoidHom.comp_apply]
      simp only [Λ, amalgLift_inr, MonoidHom.comp_apply, iB_apply, Bw, arcOf_apply]
  rw [heq, MonoidHom.coe_comp]
  exact (Bw_inj P p m).comp hΛ

lemma arc_inv (P : PolygonOfGroups n F E G) (p : Fin n) : ∀ m, VProp P p m ∧ IProp P p m
  | 0 => by
    refine ⟨V0 P p, ?_⟩
    intro a e h
    have := V0 P p ⟨0, by omega⟩ h
    exact P.inter p a e this
  | m + 1 => by
    obtain ⟨hV, hI⟩ := arc_inv P p m
    have hBd := Bd_inj P p m hV hI
    have hfK := fE_inj P p m hV
    have hfM := gE_inj P p m
    refine ⟨?_, ?_⟩
    · rintro ⟨jv, hjv⟩
      by_cases h : jv < m + 1
      · have : (arcOf P p (⟨jv, hjv⟩ : Fin (m + 2))) =
            ((Bw P p m).comp (iA (fE P p m) (gE P p m))).comp (arcOf P p (⟨jv, h⟩ : Fin (m + 1))) := by
          ext x
          simp only [MonoidHom.comp_apply, iA_apply, Bw, amalgLift_inl, arcOf_apply, emb_of]
        rw [this, MonoidHom.coe_comp, MonoidHom.coe_comp]
        exact ((Bw_inj P p m).comp (iA_injective hfK hfM)).comp (hV _)
      · have : jv = m + 1 := by omega
        subst jv
        have : (arcOf P p (⟨m + 1, hjv⟩ : Fin (m + 2))) =
            (Bw P p m).comp (iB (fE P p m) (gE P p m)) := by
          ext x
          simp only [MonoidHom.comp_apply, iB_apply, Bw, amalgLift_inr]
        rw [this, MonoidHom.coe_comp]
        exact (Bw_inj P p m).comp (iB_injective hfK hfM)
    · intro a e h
      have h2 : Bd P p (m + 1) (PresentedGroup.of (.inl a)) =
          Bd P p (m + 1) (PresentedGroup.of (.inr e)) := by
        rw [Bd_inl, Bd_inr]; exact h
      have h3 := hBd h2
      exact inter_prop (P.γ_inj _) (P.γ_inj _) a e h3


lemma castG_γ (P : PolygonOfGroups n F E G) {i t : Fin n} (h : i = t) (c : F) :
    castG E h (P.γ i c) = P.γ t c := by
  subst h; rfl

lemma castG_αγ (P : PolygonOfGroups n F E G) {i t : Fin n} (h : i = t) (c : F) :
    castG G h (P.α i (P.γ i c)) = P.α t (P.γ t c) := by
  subst h; rfl

lemma castG_symm (Fm : Fin n → Type) [∀ i, Group (Fm i)] {i t : Fin n} (h : i = t) (x : Fm i) :
    castG Fm h.symm (castG Fm h x) = x := by
  subst h; rfl

lemma sig_cast {i t : Fin n} (h : i = t) (x : G i) :
    (⟨t, castG G h x⟩ : Σ i, G i) = ⟨i, x⟩ := by
  subst h; rfl

lemma fs_fs (p : Fin n) (a b : ℕ) : finShift (finShift p a) b = finShift p (a + b) := by
  ext
  simp only [finShift]
  rw [Nat.mod_add_mod, Nat.add_assoc]

lemma fs_n (p : Fin n) : finShift p n = p := by
  ext
  simp only [finShift]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt p.2]

lemma fs_inj (p : Fin n) {a b : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ n) (hb1 : 1 ≤ b) (hb : b ≤ n)
    (h : finShift p a = finShift p b) : a = b := by
  have h1 : (p.1 + a) % n = (p.1 + b) % n := congrArg Fin.val h
  have h2 : a ≡ b [MOD n] := Nat.ModEq.add_left_cancel' p.1 h1
  rcases le_total a b with hab | hab
  · have := (Nat.modEq_iff_dvd' hab).1 h2
    rcases Nat.eq_zero_or_pos (b - a) with h0 | h0
    · omega
    · have := Nat.le_of_dvd h0 this; omega
  · have := (Nat.modEq_iff_dvd' hab).1 h2.symm
    rcases Nat.eq_zero_or_pos (a - b) with h0 | h0
    · omega
    · have := Nat.le_of_dvd h0 this; omega

lemma exists_pos (p i : Fin n) : ∃ a, a < n ∧ finShift p (a + 1) = i := by
  have hp := p.2
  have hi := i.2
  by_cases h : p.1 < i.1
  · refine ⟨i.1 - p.1 - 1, by omega, ?_⟩
    ext
    simp only [finShift]
    rw [show p.1 + (i.1 - p.1 - 1 + 1) = i.1 by omega, Nat.mod_eq_of_lt hi]
  · refine ⟨n - p.1 - 1 + i.1, by omega, ?_⟩
    ext
    simp only [finShift]
    rw [show p.1 + (n - p.1 - 1 + i.1 + 1) = n + i.1 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hi]

noncomputable def pos (p i : Fin n) : ℕ := Classical.choose (exists_pos p i)

lemma pos_lt (p i : Fin n) : pos p i < n := (Classical.choose_spec (exists_pos p i)).1

lemma pos_spec (p i : Fin n) : finShift p (pos p i + 1) = i :=
  (Classical.choose_spec (exists_pos p i)).2

lemma pos_fs (p : Fin n) (a : ℕ) (ha : a < n) : pos p (finShift p (a + 1)) = a := by
  have := pos_spec p (finShift p (a + 1))
  have := fs_inj p (by omega) (by have := pos_lt p (finShift p (a + 1)); omega) (by omega)
    (by omega) this
  omega

def polyOf (P : PolygonOfGroups n F E G) (i : Fin n) : G i →* PolygonFundGroup P :=
  MonoidHom.mk' (fun g => PresentedGroup.of ⟨i, g⟩) (by
    intro g1 g2
    have h := PresentedGroup.one_of_mem (rels := polygonRels P)
      (x := FreeGroup.of ⟨i, g1⟩ * FreeGroup.of ⟨i, g2⟩ * (FreeGroup.of ⟨i, g1 * g2⟩)⁻¹)
      (Or.inl ⟨i, g1, g2, rfl⟩)
    simp only [map_mul, map_inv] at h
    exact (mul_inv_eq_one.1 h).symm)

lemma polyOf_apply (P : PolygonOfGroups n F E G) (i : Fin n) (g : G i) :
    polyOf P i g = PresentedGroup.of ⟨i, g⟩ := rfl

lemma poly_rel (P : PolygonOfGroups n F E G) (i : Fin n) (e : E i) :
    (PresentedGroup.of ⟨i, P.α i e⟩ : PolygonFundGroup P) = PresentedGroup.of ⟨finNext i, P.β i e⟩ := by
  have h := PresentedGroup.one_of_mem (rels := polygonRels P)
    (x := FreeGroup.of ⟨i, P.α i e⟩ * (FreeGroup.of ⟨finNext i, P.β i e⟩)⁻¹)
    (Or.inr ⟨i, e, rfl⟩)
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.1 h

def toPoly (P : PolygonOfGroups n F E G) (p : Fin n) (k : ℕ) :
    ArcFundGroup P p k →* PolygonFundGroup P :=
  PresentedGroup.toGroup (f := fun x => (PresentedGroup.of ⟨finShift p (x.1.1 + 1), x.2⟩ :
      PolygonFundGroup P)) (by
    rintro r (⟨j, g1, g2, rfl⟩ | ⟨j, hj, e, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [← polyOf_apply, ← polyOf_apply, ← polyOf_apply, map_mul]; group
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one, poly_rel]
      have := sig_cast (G := G) (finNext_shift p j.1) (P.β _ e)
      rw [castG_apply] at this
      exact congrArg PresentedGroup.of this.symm)

lemma toPoly_of (P : PolygonOfGroups n F E G) (p : Fin n) (k : ℕ) (j : Fin k)
    (x : G (finShift p (j.1 + 1))) :
    toPoly P p k (PresentedGroup.of ⟨j, x⟩) = PresentedGroup.of ⟨finShift p (j.1 + 1), x⟩ := by
  simp [toPoly, PresentedGroup.toGroup.of]

lemma hL (p : Fin n) (r : ℕ) (hr : 1 ≤ r) : finShift p r = finShift p (r - 1 + 1) := by
  rw [Nat.sub_add_cancel hr]

lemma hR (p : Fin n) (r k : ℕ) (hrk : r + k = n) (hk : 1 ≤ k) :
    p = finShift (finShift p r) (k - 1 + 1) := by
  rw [fs_fs, Nat.sub_add_cancel hk, hrk, fs_n]

def iotaL (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) (hr : 1 ≤ r) :
    AmalgProd (E p) (E (finShift p r)) F (P.γ p) (P.γ (finShift p r)) →* ArcFundGroup P p r :=
  amalgLift _ _ ((arcOf P p (⟨0, by omega⟩ : Fin r)).comp (P.β p))
    ((arcOf P p (⟨r - 1, by omega⟩ : Fin r)).comp ((castG G (hL p r hr)).comp (P.α _))) (by
      intro c
      simp only [MonoidHom.comp_apply, arcOf_apply]
      rw [castG_αγ]
      exact arc_chain P p r c (r - 1) (by omega))

def iotaR (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n) (hk : 1 ≤ k) :
    AmalgProd (E p) (E (finShift p r)) F (P.γ p) (P.γ (finShift p r)) →*
      ArcFundGroup P (finShift p r) k :=
  amalgLift _ _
    ((arcOf P (finShift p r) (⟨k - 1, by omega⟩ : Fin k)).comp
      ((castG G (hR p r k hrk hk)).comp (P.α p)))
    ((arcOf P (finShift p r) (⟨0, by omega⟩ : Fin k)).comp (P.β _)) (by
      intro c
      simp only [MonoidHom.comp_apply, arcOf_apply]
      rw [castG_αγ]
      exact (arc_chain P (finShift p r) k c (k - 1) (by omega)).symm)


lemma arcOf_inj_gen (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) (j : Fin r) :
    Function.Injective (arcOf P p j) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := j.2; omega⟩
  exact (arc_inv P p m).1 j

lemma iotaL_inj (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) (hr : 2 ≤ r) :
    Function.Injective (iotaL P p r (by omega)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have : iotaL P p (m + 2) (by omega) = Bd P p (m + 1) := by
    apply PresentedGroup.ext
    rintro (a | b)
    · rw [Bd_inl]
      simp only [iotaL, amalgLift_inl]; rfl
    · rw [Bd_inr]
      simp only [iotaL, amalgLift_inr, MonoidHom.comp_apply, arcOf_apply]
      exact congrArg PresentedGroup.of (Sigma.ext (Fin.ext (by simp))
        (by (try dsimp only); rw [castG_apply]; exact cast_heq _ _))
  rw [this]
  obtain ⟨hV, hI⟩ := arc_inv P p m
  exact Bd_inj P p m hV hI

lemma heq_α (P : PolygonOfGroups n F E G) {i t : Fin n} (h : i = t) (a : E i) :
    HEq (P.α t (castG E h a)) (P.α i a) := by
  subst h; rfl

lemma iotaR_inj (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hk : 2 ≤ k) : Function.Injective (iotaR P p r k hrk (by omega)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  set q := finShift p r with hq
  have ht : p = finShift q (m + 1 + 1) := by
    rw [hq, fs_fs, show r + (m + 1 + 1) = n by omega, fs_n]
  set t := finShift q (m + 1 + 1)
  let sw : AmalgProd (E p) (E q) F (P.γ p) (P.γ q) →* AmalgProd (E q) (E t) F (P.γ q) (P.γ t) :=
    amalgLift _ _ ((iB (P.γ q) (P.γ t)).comp (castG E ht)) (iA (P.γ q) (P.γ t)) (by
      intro c
      simp only [MonoidHom.comp_apply, castG_γ, iA_apply, iB_apply]
      exact (rel_mem_c _ _ c).symm)
  let sw' : AmalgProd (E q) (E t) F (P.γ q) (P.γ t) →* AmalgProd (E p) (E q) F (P.γ p) (P.γ q) :=
    amalgLift _ _ (iB (P.γ p) (P.γ q)) ((iA (P.γ p) (P.γ q)).comp (castG E ht.symm)) (by
      intro c
      simp only [MonoidHom.comp_apply, castG_γ, iA_apply, iB_apply]
      exact (rel_mem_c _ _ c).symm)
  have hsw : Function.Injective sw := by
    have : sw'.comp sw = MonoidHom.id _ := by
      apply PresentedGroup.ext
      rintro (a | b)
      · simp only [sw, sw', MonoidHom.comp_apply, amalgLift_inl, amalgLift_inr, iB_apply,
          iA_apply, castG_symm, MonoidHom.id_apply]
      · simp only [sw, sw', MonoidHom.comp_apply, amalgLift_inl, amalgLift_inr, iB_apply,
          iA_apply, MonoidHom.id_apply]
    exact Function.LeftInverse.injective (g := sw') (fun x => DFunLike.congr_fun this x)
  have : iotaR P p r (m + 2) hrk (by omega) = (Bd P q (m + 1)).comp sw := by
    apply PresentedGroup.ext
    rintro (a | b)
    · simp only [iotaR, amalgLift_inl, MonoidHom.comp_apply, sw, iB_apply, arcOf_apply]
      rw [Bd_inr]
      exact congrArg PresentedGroup.of (Sigma.ext (Fin.ext (by simp))
        (by rw [castG_apply]; exact (cast_heq _ _).trans (heq_α P ht a).symm))
    · simp only [iotaR, amalgLift_inr, MonoidHom.comp_apply, sw, iA_apply, arcOf_apply]
      rw [Bd_inl]
      rfl
  rw [this, MonoidHom.coe_comp]
  obtain ⟨hV, hI⟩ := arc_inv P q m
  exact (Bd_inj P q m hV hI).comp hsw


abbrev TT (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n) (hr : 1 ≤ r)
    (hk : 1 ≤ k) : Type :=
  AmalgProd (ArcFundGroup P p r) (ArcFundGroup P (finShift p r) k)
    (AmalgProd (E p) (E (finShift p r)) F (P.γ p) (P.γ (finShift p r)))
    (iotaL P p r hr) (iotaR P p r k hrk hk)

lemma hposR (p i : Fin n) (r : ℕ) (h : ¬ pos p i < r) :
    i = finShift (finShift p r) (pos p i - r + 1) := by
  rw [fs_fs, show r + (pos p i - r + 1) = pos p i + 1 by omega, pos_spec]

noncomputable def phiGen (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) : (Σ i, G i) → TT P p r k hrk hr hk
  | ⟨i, x⟩ => if h : pos p i < r then
      PresentedGroup.of (.inl (PresentedGroup.of ⟨⟨pos p i, h⟩, castG G (pos_spec p i).symm x⟩))
    else PresentedGroup.of (.inr (PresentedGroup.of ⟨⟨pos p i - r, by
      have := pos_lt p i; omega⟩, castG G (hposR p i r h) x⟩))

lemma phiL (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (j : ℕ) (hj : j < r) (x : G (finShift p (j + 1))) :
    phiGen P p r k hrk hr hk ⟨finShift p (j + 1), x⟩ =
      PresentedGroup.of (.inl (PresentedGroup.of ⟨⟨j, hj⟩, x⟩)) := by
  have hp := pos_fs p j (by omega)
  simp only [phiGen]
  rw [dif_pos (by rw [hp]; exact hj)]
  exact congrArg (fun y => PresentedGroup.of (Sum.inl (PresentedGroup.of y)))
    (Sigma.ext (Fin.ext hp) (by (try dsimp only); rw [castG_apply]; exact cast_heq _ _))

lemma phiR (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (j : ℕ) (hj : j < k) (x : G (finShift (finShift p r) (j + 1))) :
    phiGen P p r k hrk hr hk ⟨finShift (finShift p r) (j + 1), x⟩ =
      PresentedGroup.of (.inr (PresentedGroup.of ⟨⟨j, hj⟩, x⟩)) := by
  have hq : finShift (finShift p r) (j + 1) = finShift p (r + j + 1) := by
    rw [fs_fs, Nat.add_assoc]
  have hp : pos p (finShift (finShift p r) (j + 1)) = r + j := by
    rw [hq]; exact pos_fs p (r + j) (by omega)
  simp only [phiGen]
  rw [dif_neg (by rw [hp]; omega)]
  exact congrArg (fun y => PresentedGroup.of (Sum.inr (PresentedGroup.of y)))
    (Sigma.ext (Fin.ext (by simp only; omega)) (by (try dsimp only); rw [castG_apply]; exact cast_heq _ _))

lemma phiR' (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (j : ℕ) (hj : j < k) (i : Fin n)
    (h : finShift (finShift p r) (j + 1) = i) (x : G i) :
    phiGen P p r k hrk hr hk ⟨i, x⟩ =
      PresentedGroup.of (.inr (PresentedGroup.of ⟨⟨j, hj⟩, castG G h.symm x⟩)) := by
  subst h
  rw [phiR]; rfl

lemma phiL' (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (j : ℕ) (hj : j < r) (i : Fin n)
    (h : finShift p (j + 1) = i) (x : G i) :
    phiGen P p r k hrk hr hk ⟨i, x⟩ =
      PresentedGroup.of (.inl (PresentedGroup.of ⟨⟨j, hj⟩, castG G h.symm x⟩)) := by
  subst h
  rw [phiL]; rfl

lemma heq_β (P : PolygonOfGroups n F E G) {i t : Fin n} (h : i = t) (a : E i) :
    HEq (P.β t (castG E h a)) (P.β i a) := by
  subst h; rfl

lemma side (p i : Fin n) (r k : ℕ) (hrk : r + k = n) :
    (∃ a, a < r ∧ finShift p (a + 1) = i) ∨ (∃ j, j < k ∧ finShift (finShift p r) (j + 1) = i) := by
  by_cases h : pos p i < r
  · exact Or.inl ⟨pos p i, h, pos_spec p i⟩
  · refine Or.inr ⟨pos p i - r, by have := pos_lt p i; omega, (hposR p i r h).symm⟩


lemma phi_rels (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∀ w ∈ polygonRels P, FreeGroup.lift (phiGen P p r k hrk hr hk) w = 1 := by
  rintro w (⟨i, g1, g2, rfl⟩ | ⟨i, e, rfl⟩)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, phiGen]
    split_ifs with h
    · rw [← arcOf_apply, ← arcOf_apply, ← arcOf_apply, ← iA_apply, ← iA_apply, ← iA_apply]
      simp only [map_mul]
      group
    · rw [← arcOf_apply, ← arcOf_apply, ← arcOf_apply, ← iB_apply, ← iB_apply, ← iB_apply]
      simp only [map_mul]
      group
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one]
    rcases side p i r k hrk with ⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩
    · by_cases ha1 : a + 1 < r
      · rw [phiL P p r k hrk hr hk a ha, ← sig_cast (finNext_shift p a) (P.β _ e),
          phiL P p r k hrk hr hk (a + 1) ha1]
        exact congrArg (fun y => PresentedGroup.of (Sum.inl y)) (arc_rel P p ⟨a, ha⟩ ha1 e)
      · have har : a + 1 = r := by omega
        subst har
        rw [phiL P p (a + 1) k hrk hr hk a ha]
        rw [phiR' P p (a + 1) k hrk hr hk 0 (by omega) (finNext (finShift p (a + 1))) rfl]
        have := rel_mem_c (iotaL P p (a + 1) hr) (iotaR P p (a + 1) k hrk hk)
          (PresentedGroup.of (.inr e))
        simp only [iotaL, iotaR, amalgLift_inr, MonoidHom.comp_apply, arcOf_apply] at this
        refine Eq.trans ?_ (this.trans ?_)
        · exact congrArg (fun y => PresentedGroup.of (Sum.inl (PresentedGroup.of y)))
            (Sigma.ext (Fin.ext (by simp)) (by
              (try dsimp only); rw [castG_apply]; exact (cast_heq _ _).symm))
        · exact congrArg (fun y => PresentedGroup.of (Sum.inr (PresentedGroup.of y)))
            (Sigma.ext rfl (by (try dsimp only); rw [castG_apply]; exact (cast_heq _ _).symm))
    · by_cases hj1 : j + 1 < k
      · rw [phiR P p r k hrk hr hk j hj, ← sig_cast (finNext_shift (finShift p r) j) (P.β _ e),
          phiR P p r k hrk hr hk (j + 1) hj1]
        exact congrArg (fun y => PresentedGroup.of (Sum.inr y))
          (arc_rel P (finShift p r) ⟨j, hj⟩ hj1 e)
      · have hjk : j + 1 = k := by omega
        subst hjk
        have hp : finShift (finShift p r) (j + 1) = p := by rw [fs_fs, hrk, fs_n]
        rw [phiR P p r (j + 1) hrk hr hk j hj]
        have h0 : finShift p (0 + 1) = finNext (finShift (finShift p r) (j + 1)) := by
          rw [hp]; rfl
        rw [phiL' P p r (j + 1) hrk hr hk 0 (by omega) _ h0]
        have := rel_mem_c (iotaL P p r hr) (iotaR P p r (j + 1) hrk hk)
          (PresentedGroup.of (.inl (castG E hp e)))
        simp only [iotaL, iotaR, amalgLift_inl, MonoidHom.comp_apply, arcOf_apply] at this
        have e1 : (PresentedGroup.of (Sum.inr (PresentedGroup.of ⟨⟨j, hj⟩, P.α _ e⟩)) :
            TT P p r (j + 1) hrk hr hk) = PresentedGroup.of (Sum.inr (PresentedGroup.of
              ⟨⟨j + 1 - 1, by omega⟩, castG G (hR p r (j + 1) hrk hk) (P.α p (castG E hp e))⟩)) :=
          congrArg (fun y => PresentedGroup.of (Sum.inr (PresentedGroup.of y)))
            (Sigma.ext (Fin.ext (by simp)) (by
              (try dsimp only); rw [castG_apply]
              exact (heq_α P hp e).symm.trans (cast_heq _ _).symm))
        have e2 : (PresentedGroup.of (Sum.inl (PresentedGroup.of ⟨⟨0, by omega⟩,
            castG G h0.symm (P.β _ e)⟩)) : TT P p r (j + 1) hrk hr hk) =
            PresentedGroup.of (Sum.inl (PresentedGroup.of ⟨⟨0, by omega⟩, P.β p (castG E hp e)⟩)) :=
          congrArg (fun y => PresentedGroup.of (Sum.inl (PresentedGroup.of y)))
            (Sigma.ext rfl (by
              (try dsimp only); rw [castG_apply]
              exact (cast_heq _ _).trans (heq_β P hp e).symm))
        rw [e1, e2]
        exact this.symm


noncomputable def Phi (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) : PolygonFundGroup P →* TT P p r k hrk hr hk :=
  PresentedGroup.toGroup (phi_rels P p r k hrk hr hk)

lemma Phi_of (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (x : Σ i, G i) :
    Phi P p r k hrk hr hk (PresentedGroup.of x) = phiGen P p r k hrk hr hk x := by
  simp [Phi, PresentedGroup.toGroup.of]

lemma psi_compat (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (toPoly P p r).comp (iotaL P p r hr) = (toPoly P (finShift p r) k).comp (iotaR P p r k hrk hk) := by
  apply PresentedGroup.ext
  rintro (a | b)
  · simp only [MonoidHom.comp_apply, iotaL, iotaR, amalgLift_inl, arcOf_apply]
    erw [toPoly_of, toPoly_of]
    rw [sig_cast]
    exact (poly_rel P p a).symm
  · simp only [MonoidHom.comp_apply, iotaL, iotaR, amalgLift_inr, arcOf_apply]
    erw [toPoly_of, toPoly_of]
    rw [sig_cast]
    exact poly_rel P _ b

noncomputable def Psi (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) : TT P p r k hrk hr hk →* PolygonFundGroup P :=
  amalgLift _ _ (toPoly P p r) (toPoly P (finShift p r) k)
    (fun c => DFunLike.congr_fun (psi_compat P p r k hrk hr hk) c)

lemma Phi_toPolyL (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (Phi P p r k hrk hr hk).comp (toPoly P p r) = iA _ _ := by
  apply PresentedGroup.ext
  rintro ⟨j, x⟩
  rw [MonoidHom.comp_apply, toPoly_of, Phi_of, phiL P p r k hrk hr hk j.1 j.2]
  rfl

lemma Phi_toPolyR (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (Phi P p r k hrk hr hk).comp (toPoly P (finShift p r) k) = iB _ _ := by
  apply PresentedGroup.ext
  rintro ⟨j, x⟩
  rw [MonoidHom.comp_apply, toPoly_of, Phi_of, phiR P p r k hrk hr hk j.1 j.2]
  rfl

lemma Psi_Phi (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (Psi P p r k hrk hr hk).comp (Phi P p r k hrk hr hk) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  rintro ⟨i, x⟩
  rw [MonoidHom.comp_apply, Phi_of, MonoidHom.id_apply]
  rcases side p i r k hrk with ⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [phiL P p r k hrk hr hk a ha, Psi, amalgLift_inl, toPoly_of]
  · rw [phiR P p r k hrk hr hk j hj, Psi, amalgLift_inr, toPoly_of]

lemma Phi_Psi (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ) (hrk : r + k = n)
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (Phi P p r k hrk hr hk).comp (Psi P p r k hrk hr hk) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  rintro (y | y)
  · rw [MonoidHom.comp_apply, Psi, amalgLift_inl, MonoidHom.id_apply]
    exact DFunLike.congr_fun (Phi_toPolyL P p r k hrk hr hk) y
  · rw [MonoidHom.comp_apply, Psi, amalgLift_inr, MonoidHom.id_apply]
    exact DFunLike.congr_fun (Phi_toPolyR P p r k hrk hr hk) y


theorem part2_gen (n : ℕ) (F : Type) [Group F]
    (E : Fin n → Type) [∀ i, Group (E i)]
    (G : Fin n → Type) [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r k : ℕ)
    (hr1 : 2 ≤ r) (hk2 : 2 ≤ k) (hrk : r + k = n) :
    let q := finShift p r
    let C := AmalgProd (E p) (E q) F (P.γ p) (P.γ q)
    let L := ArcFundGroup P p r
    let R := ArcFundGroup P q k
    ∃ (ιL : C →* L) (ιR : C →* R)
      (toPolyL : L →* PolygonFundGroup P) (toPolyR : R →* PolygonFundGroup P)
      (e : PolygonFundGroup P ≃* AmalgProd L R C ιL ιR),
      (∀ a : E p,
        ιL (PresentedGroup.of (.inl a)) =
          PresentedGroup.of ⟨⟨0, by omega⟩, P.β p a⟩) ∧
      (∀ b : E q,
        ιL (PresentedGroup.of (.inr b)) =
          PresentedGroup.of ⟨⟨r - 1, by omega⟩,
            cast (congrArg G (hL p r (by omega))) (P.α q b)⟩) ∧
      (∀ a : E p,
        ιR (PresentedGroup.of (.inl a)) =
          PresentedGroup.of ⟨⟨k - 1, by omega⟩,
            cast (congrArg G (hR p r k hrk (by omega))) (P.α p a)⟩) ∧
      (∀ b : E q,
        ιR (PresentedGroup.of (.inr b)) =
          PresentedGroup.of ⟨⟨0, by omega⟩, P.β q b⟩) ∧
      Function.Injective ιL ∧
      Function.Injective ιR ∧
      Function.Injective toPolyL ∧
      Function.Injective toPolyR ∧
      (∀ x : L, e (toPolyL x) = PresentedGroup.of (.inl x)) ∧
      (∀ y : R, e (toPolyR y) = PresentedGroup.of (.inr y)) ∧
      (∀ (i : Fin n),
        Function.Injective (fun g : G i =>
          PresentedGroup.of (rels := polygonRels P) ⟨i, g⟩)) := by
  intro q C L R
  have hr : 1 ≤ r := by omega
  have hk : 1 ≤ k := by omega
  have hιL := iotaL_inj P p r hr1
  have hιR := iotaR_inj P p r k hrk hk2
  have hPL := Phi_toPolyL P p r k hrk hr hk
  have hPR := Phi_toPolyR P p r k hrk hr hk
  have hTL : Function.Injective (toPoly P p r) := by
    intro x y hxy
    apply iA_injective hιL hιR
    rw [← DFunLike.congr_fun hPL x, ← DFunLike.congr_fun hPL y, MonoidHom.comp_apply,
      MonoidHom.comp_apply, hxy]
  have hTR : Function.Injective (toPoly P (finShift p r) k) := by
    intro x y hxy
    apply iB_injective hιL hιR
    rw [← DFunLike.congr_fun hPR x, ← DFunLike.congr_fun hPR y, MonoidHom.comp_apply,
      MonoidHom.comp_apply, hxy]
  refine ⟨iotaL P p r hr, iotaR P p r k hrk hk, toPoly P p r, toPoly P (finShift p r) k,
    MonoidHom.toMulEquiv (Phi P p r k hrk hr hk) (Psi P p r k hrk hr hk)
      (Psi_Phi P p r k hrk hr hk) (Phi_Psi P p r k hrk hr hk), ?_, ?_, ?_, ?_, hιL, hιR, hTL, hTR,
    ?_, ?_, ?_⟩
  · intro a
    simp only [iotaL, amalgLift_inl]; rfl
  · intro b
    simp only [iotaL]
    erw [amalgLift_inr]
    simp only [MonoidHom.comp_apply, arcOf_apply, castG_apply]
    rfl
  · intro a
    simp only [iotaR]
    erw [amalgLift_inl]
    simp only [MonoidHom.comp_apply, arcOf_apply, castG_apply]
  · intro b
    simp only [iotaR, amalgLift_inr]; rfl
  · intro x
    exact DFunLike.congr_fun hPL x
  · intro y
    exact DFunLike.congr_fun hPR y
  · intro i
    rcases side p i r k hrk with ⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩
    · have : (fun g : G (finShift p (a + 1)) => PresentedGroup.of (rels := polygonRels P)
          ⟨finShift p (a + 1), g⟩) = (toPoly P p r) ∘ (arcOf P p (⟨a, ha⟩ : Fin r)) := by
        funext g
        simp only [Function.comp_apply, arcOf_apply, toPoly_of]
      rw [this]
      exact hTL.comp (arcOf_inj_gen P p r _)
    · have : (fun g : G (finShift (finShift p r) (j + 1)) =>
          PresentedGroup.of (rels := polygonRels P) ⟨finShift (finShift p r) (j + 1), g⟩) =
          (toPoly P (finShift p r) k) ∘ (arcOf P (finShift p r) (⟨j, hj⟩ : Fin k)) := by
        funext g
        simp only [Function.comp_apply, arcOf_apply, toPoly_of]
      rw [this]
      exact hTR.comp (arcOf_inj_gen P (finShift p r) k _)

end arcs

end OMA.X162C

theorem OMA.solution : type_of% @OMA.S_mo_283655.main := by
  refine ⟨?_, ?_, OMA.X162C.part3_holds⟩
  · intro A B C _ _ _ fA fB hA hB
    exact ⟨OMA.X162C.iA fA fB, OMA.X162C.iB fA fB, fun a => rfl, fun b => rfl,
      OMA.X162C.iA_injective hA hB, OMA.X162C.iB_injective hA hB,
      OMA.X162C.inter_prop hA hB, OMA.X162C.alt_nontrivial hA hB⟩
  · intro n F _ E _ G _ P p r hn hr1 hr2
    exact OMA.X162C.part2_gen n F E G P p r (n - r) hr1 (by omega) (by omega)
