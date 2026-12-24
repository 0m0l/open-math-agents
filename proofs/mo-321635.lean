import OMAStatements.S_mo_321635
import Mathlib

/-!
Swaps detect nontrivial factors and missing cones. In the matrix charts
use the cyclic vector and its first image as a basis. For the retraction
extract a single congruence class of exponents using inverse Frobenius.
The last obstruction follows by evaluation in the residue field.
-/

open OMA.S_mo_321635 Equiv in
theorem OMA.solution : type_of% @OMA.S_mo_321635.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I K _ _ n hn v cones hem
    constructor
    · rintro ⟨⟨ι,hi⟩,hk,hq,hb⟩
      have n2 : n = 2 := by
        by_contra h
        let a : Fin n := ⟨0,by omega⟩
        let b : Fin n := ⟨1,by omega⟩
        let c : Fin n := ⟨2,by omega⟩
        have ab : a ≠ b := by simp [a,b]
        have ac : a ≠ c := by simp [a,c]
        have bc : b ≠ c := by simp [b,c]
        have e : swap a b * swap b c = swap b c * swap a b := hi (by rw [map_mul,map_mul,mul_comm])
        have he := DFunLike.congr_fun e a
        simp [Perm.mul_apply, swap_apply_def, ab, ac] at he
        exact bc he
      subst n
      have char : (2 : K) ≠ 0 := by
        intro h
        have e : swap (0 : Fin 2) 1 = 1 := by
          apply hi
          rw [map_one]
          funext x
          apply Units.ext
          let z := ι (swap (0 : Fin 2) 1) x
          have ez : z*z = 1 := by
            change (ι (swap (0 : Fin 2) 1) * ι (swap 0 1)) x = _
            rw [← map_mul, swap_mul_self, map_one]; rfl
          have sq : (z : K)^2 = 1 := by rw [pow_two, ← Units.val_mul, ez]; rfl
          change (z : K) = 1
          rcases sq_eq_one_iff.mp sq with he|he
          · exact he
          · rw [he]; linear_combination -h
        exact (by decide : (1 : Fin 2) ≠ 0) (by simpa using DFunLike.congr_fun e 0)
      have triv (B : Type) (h : FixedPower 2 B) (x y : B) : x = y := by
        simpa using h (swap 0 1) (fun i => if i = 0 then y else x) 0
      have bij : Function.Bijective (divisor v) := by
        constructor
        · apply LinearMap.ker_eq_bot.mp
          exact eq_bot_iff.mpr fun x hx =>
            congrArg Subtype.val (triv _ hk ⟨x,hx⟩ 0)
        · intro y
          exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (divisor v))).mp
            (triv _ hq (Submodule.Quotient.mk y) 0)
      have card := (LinearEquiv.ofBijective _ bij).finrank_eq
      simp at card
      refine ⟨rfl,char,by omega,bij,?_⟩
      apply Set.eq_univ_of_forall
      intro S
      by_contra hs
      let Z : Set (Fin 2 × I) := {x | x.1 = 0 ∧ x.2 ∈ S}
      have nz : ¬ present cones Z := fun h => hs (by simpa [Z] using h 0)
      obtain ⟨W,⟨hw,hnw⟩,hm⟩ := (Set.toFinite {W | W ⊆ Z ∧ ¬ present cones W}).exists_minimal
        ⟨Z,Set.Subset.rfl,nz⟩
      have hmin : Minimal (fun W => ¬ present cones W) W :=
        ⟨hnw,fun _ hn hle => hm ⟨hle.trans hw,hn⟩ hle⟩
      apply hnw
      intro i
      suffices {j | (i,j) ∈ W} = ∅ by rw [this]; exact hem
      apply Set.eq_empty_of_forall_notMem
      intro j hj
      have hi0 : i = 0 := (hw hj).1
      subst i
      have e : swap (0 : Fin 2) 1 0 = 0 := (hw ((hb bij W hmin (swap 0 1) 0 j).mpr hj)).1
      simp at e
    · rintro ⟨rfl,hk,_,bij,rfl⟩
      let f : Perm (Fin 2) →* Kˣ := (Units.map (Int.castRingHom K).toMonoidHom).comp Perm.sign
      have inj : Function.Injective f := by
        apply (injective_iff_map_eq_one f).mpr
        intro σ h
        have alt : σ = 1 ∨ σ = swap 0 1 := by
          have all : ∀ τ : Perm (Fin 2), τ = 1 ∨ τ = swap 0 1 := by decide
          exact all σ
        rcases alt with e|rfl
        · exact e
        have e := congrArg Units.val h
        simp [f] at e
        exact (hk (by linear_combination -e)).elim
      refine ⟨⟨{ toFun := fun σ _ => f σ, map_one' := ?_, map_mul' := ?_ }, ?_⟩, ?_, ?_, ?_⟩
      · funext i; exact map_one f
      · intro a b; funext i; exact map_mul f a b
      · intro a b h; exact inj (congrFun h (0,0))
      · intro σ g i
        apply Subtype.ext
        exact bij.1 ((LinearMap.mem_ker.mp (g _).property).trans (LinearMap.mem_ker.mp (g _).property).symm)
      · intro σ g i
        have zero (x : (I → ℤ) ⧸ LinearMap.range (divisor v)) : x = 0 := by
          induction x using Submodule.Quotient.induction_on with
          | _ x => exact (Submodule.Quotient.mk_eq_zero _).mpr (bij.2 x)
        exact (zero _).trans (zero _).symm
      · intro _ Z hm
        exact (hm.1 (fun _ => Set.mem_univ _)).elim
  · intro R _ hu
    have gen {X Y : Mat R} (h : CyclicPair X Y) : ∃ u v : R, u * X 1 0 + v * Y 1 0 = 1 := by
      obtain ⟨P,hP,h00,hp⟩ := h.2 0 1
      rw [← hp]
      clear hp h00
      induction hP using Algebra.adjoin_induction with
      | mem Z hz =>
        rcases hz with rfl|hz
        · exact ⟨1,0,by ring⟩
        · rw [Set.mem_singleton_iff.mp hz]
          exact ⟨0,1,by ring⟩
      | algebraMap a => exact ⟨0,0,by simp [Algebra.algebraMap_eq_smul_one]⟩
      | add A B _ _ ha hb =>
        obtain ⟨a,b,e⟩ := ha
        obtain ⟨c,d,f⟩ := hb
        exact ⟨a+c,b+d,by rw [Matrix.add_apply, ← e, ← f]; ring⟩
      | mul A B _ _ ha hb =>
        obtain ⟨a,b,e⟩ := ha
        obtain ⟨c,d,f⟩ := hb
        exact ⟨a*B 0 0+A 1 1*c,b*B 0 0+A 1 1*d,by
          rw [Matrix.mul_apply, Fin.sum_univ_two, ← e, ← f]; ring⟩
    have solve (x : R) (h : IsUnit x) (y : R) : ∃ a, x*a = y :=
      ⟨↑h.unit⁻¹ * y, h.unit.mul_inv_cancel_left y⟩
    have chart (X Y : Mat R) (h : X*Y = Y*X) (hx : IsUnit (X 1 0)) :
        ∃ p : Patch R, Same X Y (fstMat p) (sndMat p) := by
      obtain ⟨a,ha⟩ := solve _ hu (X 0 0 + X 1 1)
      obtain ⟨s,hs⟩ := solve _ hx (Y 1 0)
      let b := Y 0 0 - s*X 0 0 + s*a
      refine ⟨(a,b,s,a^2+X 0 1*X 1 0-X 0 0*X 1 1), !![1,X 0 0;0,X 1 0], rfl,rfl,?_,?_,?_⟩
      · simpa [Matrix.det_fin_two] using hx
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [fstMat,Matrix.mul_apply,Fin.sum_univ_two,ha] <;> ring
      · have e (i : Fin 2) := congrArg (fun Z : Mat R => Z i 0) h
        simp [Matrix.mul_apply,Fin.sum_univ_two, ← hs] at e
        ext i j
        fin_cases i <;> fin_cases j <;> simp [sndMat,Matrix.mul_apply,Fin.sum_univ_two,b, ← hs]
        · ring
        · linear_combination -e.1 - s*X 0 0*ha
        · linear_combination -e.2 - s*X 1 0*ha
    have overlap (a b s c d e t f : R) : Same (fstMat (a,b,s,c)) (sndMat (a,b,s,c))
        (sndMat (d,e,t,f)) (fstMat (d,e,t,f)) ↔
        d = b ∧ e = a ∧ s*t = 1 ∧ f = s^2*c := by
      constructor
      · rintro ⟨P,h0,h1,_,hx,hy⟩
        have x (i j : Fin 2) := congrArg (fun M : Mat R => M i j) hx
        have y (i j : Fin 2) := congrArg (fun M : Mat R => M i j) hy
        have a0 := y 0 0
        have a1 := y 1 0
        simp [fstMat,sndMat,Matrix.mul_apply,Fin.sum_univ_two,h0,h1] at a0 a1
        have b0 := x 0 0
        have b1 := x 1 0
        have c0 := y 0 1
        have c1 := y 1 1
        simp [fstMat,sndMat,Matrix.mul_apply,Fin.sum_univ_two,h0,h1,← a0,← a1] at b0 b1 c0 c1
        have st : s*t = 1 := by linear_combination -b1
        have db : d = b := by
          apply hu.mul_left_cancel
          apply (isUnit_of_mul_isUnit_left (show IsUnit (s*t) by rw [st]; exact isUnit_one)).mul_left_cancel
          linear_combination -c1
        subst d
        exact ⟨rfl,by linear_combination -b0 + a*st,st,by linear_combination -c0⟩
      · rintro ⟨hd,he,st,hf⟩
        subst d e f
        refine ⟨!![1,b-s*a;0,s],rfl,rfl,?_,?_,?_⟩
        · simpa [Matrix.det_fin_two] using (isUnit_of_mul_isUnit_left (show IsUnit (s*t) by rw [st]; exact isUnit_one))
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [fstMat,sndMat,Matrix.mul_apply,Fin.sum_univ_two]
          · linear_combination a*st
          · linear_combination (a*b-s*c)*st
          · exact st.symm
          · linear_combination -b*st
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [fstMat,sndMat,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
    refine ⟨gen, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ X Y h
      obtain ⟨u,v,e⟩ := gen h
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one e with h1|h1
      · exact Or.inl (chart X Y h.1 (isUnit_of_mul_isUnit_right h1))
      · exact Or.inr (chart Y X h.1.symm (isUnit_of_mul_isUnit_right h1))
    · rintro ⟨a,b,s,c⟩
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [fstMat,sndMat,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
      · intro x y
        let X := fstMat (a,b,s,c)
        let Y := sndMat (a,b,s,c)
        let M := Algebra.adjoin R ({X,Y} : Set (Mat R))
        refine ⟨x • (1 : Mat R) + y • X, M.add_mem (M.smul_mem (M.one_mem) _)
          (M.smul_mem (Algebra.subset_adjoin (by simp : X ∈ ({X,Y} : Set (Mat R)))) _), ?_, ?_⟩ <;>
          simp [X,fstMat]
    · rintro ⟨a,b,s,c⟩ ⟨d,e,t,f⟩
      constructor
      · rintro ⟨P,h0,h1,_,hx,hy⟩
        have x (i j : Fin 2) := congrArg (fun M : Mat R => M i j) hx
        have a0 := x 0 0
        have a1 := x 1 0
        simp [fstMat,Matrix.mul_apply,Fin.sum_univ_two,h0,h1] at a0 a1
        have pe : P = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h0,h1,a0.symm,a1.symm]
        rw [pe, mul_one, one_mul] at hx hy
        have ad := congrArg (fun M : Mat R => M 1 1) hx
        have cf := congrArg (fun M : Mat R => M 0 1) hx
        have be := congrArg (fun M : Mat R => M 0 0) hy
        have st := congrArg (fun M : Mat R => M 1 0) hy
        simp [fstMat,sndMat] at ad cf be st
        have := hu.mul_left_cancel ad
        subst d t
        have hcf := sub_left_inj.mp cf
        have hbe := sub_left_inj.mp be
        rw [hcf,hbe]
      · intro h
        rw [h]
        exact ⟨1,by simp,by simp,by simp,by simp,by simp⟩
    · exact overlap
    · rintro ⟨i,j,k,l⟩ ⟨u,v,w,z⟩ ⟨a,b,s,c⟩
      simp [actX,actY,mul_pow,mul_assoc,mul_comm,mul_left_comm]
    · rintro ⟨i,j,k,l⟩ ⟨a,b,s,c⟩ ⟨d,e,t,f⟩ h
      obtain ⟨rfl,rfl,st,rfl⟩ := (overlap ..).mp h
      apply (overlap ..).mpr
      refine ⟨rfl,rfl,?_,?_⟩
      · rw [mul_mul_mul_comm, Units.mul_inv, st, one_mul]
      · ring
    · intro a b s c
      constructor
      · rintro ⟨⟨i,j,k,l⟩,h,_⟩
        simp [actX] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        exact ⟨i.isUnit,j.isUnit,k.isUnit,l.isUnit⟩
      · rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩,⟨l,rfl⟩⟩
        refine ⟨(i,j,k,l),by simp [actX],?_⟩
        rintro ⟨u,v,w,z⟩ h
        simpa [actX, Units.val_inj] using h
  · intro K B _ _ d r p _ _ _ _ D φ hφ reg
    let M := Fin d → ℤ
    let c := φ 1
    obtain ⟨u,hu⟩ : ∃ u, c.coeff u ≠ 0 := by
      by_contra! h
      apply hφ
      ext z
      exact h z
    let F := fun j : c.coeff.support × Fin d => |j.1.val j.2 - u j.2|
    obtain ⟨L,hL⟩ := ((Set.finite_range F).union (Set.finite_range (D u))).bddAbove
    have pp : p.Prime := Fact.out
    obtain ⟨e,he⟩ := pow_unbounded_of_one_lt L (show (1:ℤ) < p by exact_mod_cast pp.one_lt)
    let q := p ^ e
    have qq : (0:ℤ) < q := by exact_mod_cast pow_pos pp.pos e
    have large : L < (q:ℤ) := by simpa [q] using he
    let j : M → M := fun z => u + q • z
    have inj : Function.Injective j := by
      intro x y h
      have eq := add_left_cancel (show u + q • x = u + q • y from h)
      funext i
      have hxy : q • (x i) = q • (y i) := congrFun eq i
      rw [nsmul_eq_mul, nsmul_eq_mul] at hxy
      exact mul_left_cancel₀ qq.ne' hxy
    let ρ := (iterateFrobeniusEquiv K p e).symm
    let P : Laurent K d →+ Laurent K d :=
      { toFun := fun g => AddMonoidAlgebra.ofCoeff
          ((Finsupp.comapDomain j g.coeff inj.injOn).mapRange (fun a => ρ (a / c.coeff u))
            (by simp))
        map_zero' := by ext z; simp
        map_add' := by
          intro g h
          ext z
          simp [Finsupp.comapDomain_apply, add_div] }
    have coeff (g : Laurent K d) (z : M) : (P g).coeff z = ρ (g.coeff (j z) / c.coeff u) := rfl
    have unit : P c = 1 := by
      ext z
      rw [coeff]
      by_cases hz : z = 0
      · simp [hz,j,div_self hu,AddMonoidAlgebra.one_def]
      have h : c.coeff (j z) = 0 := by
        by_contra hc
        apply hz
        funext i
        have hle : |j z i - u i| ≤ L :=
          hL (Or.inl ⟨(⟨j z,Finsupp.mem_support_iff.mpr hc⟩,i),rfl⟩)
        change |u i + q • z i - u i| ≤ L at hle
        rw [add_sub_cancel_left, nsmul_eq_mul, abs_mul, abs_of_pos qq] at hle
        change z i = 0
        by_contra hi
        have hzi : 1 ≤ |z i| := by
          cases le_total 0 (z i) with
          | inl h => rw [abs_of_nonneg h]; omega
          | inr h => rw [abs_of_nonpos h]; omega
        have hi' := mul_le_mul_of_nonneg_left hzi qq.le
        nlinarith
      simp [h,AddMonoidAlgebra.one_def,Ne.symm hz]
    have ch : ExpChar (Laurent K d) p :=
      expChar_of_injective_algebraMap (algebraMap K (Laurent K d)).injective p
    have compat (g h : Laurent K d) : P (g ^ q * h) = g * P h := by
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => rw [zero_pow (by exact_mod_cast qq.ne'),zero_mul,map_zero,zero_mul]
      | add x y hx hy =>
        unfold q at hx hy ⊢
        rw [add_pow_expChar_pow, add_mul, map_add, hx, hy, add_mul]
      | single m a =>
        ext z
        rw [coeff, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single_mul_apply,
          AddMonoidAlgebra.coeff_single_mul_apply, coeff]
        rw [show -(q • m) + j z = j (-m+z) by unfold j; rw [smul_add, smul_neg]; abel,
          mul_div_assoc, map_mul, show ρ (a^q) = a from (iterateFrobeniusEquiv K p e).symm_apply_apply a]
    let ψ := P.comp (φ.comp (iterateFrobenius B p e).toAddMonoidHom)
    refine ⟨ψ, ?_, ?_, ?_⟩
    · change P (φ (1 ^ q)) = 1
      rw [one_pow]; exact unit
    · intro b z hz i
      change (P (φ (b ^ q))).coeff z ≠ 0 at hz
      rw [coeff] at hz
      have hn : (φ (b ^ q)).coeff (j z) ≠ 0 := by intro h; simp [h] at hz
      have h := reg _ _ hn i
      have hle : D u i ≤ L := hL (Or.inr ⟨i,rfl⟩)
      unfold j at h
      rw [map_add, map_nsmul] at h
      change 0 ≤ D u i + q • D z i at h
      rw [nsmul_eq_mul] at h
      by_contra! hi
      have := mul_le_mul_of_nonneg_left (show D z i ≤ -1 by omega) qq.le
      linarith
    · intro a g h b
      have pow (k : ℕ) (x : B) : φ (a^k*x) = g^k*φ x := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', mul_assoc, h, ih, pow_succ', mul_assoc]
      change P (φ ((a*b)^q)) = g * P (φ (b^q))
      rw [mul_pow,pow,compat]
  · intro K B _ _ n θ x hx hn
    rintro ⟨b,h⟩
    have e := congrArg x h
    simp [map_sum,hx,Fintype.card_perm,hn] at e
