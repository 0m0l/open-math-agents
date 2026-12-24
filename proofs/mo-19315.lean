import OMAStatements.S_mo_19315
open OMA.S_mo_19315 Lean.Grind

theorem OMA.solution : type_of% @OMA.S_mo_19315.main := by
  refine ⟨by decide,?_,?_⟩
  · intro g h v w
    rcases g with ⟨a,b,c⟩
    simp only [move,mul,pair,Prod.mk.injEq]
    grind
  · intro K M ik im β c ρ d be bz cl cr re ra
    have left (g : D) : mul unit g = g := by
      rcases g with ⟨a,b,c⟩
      simp only [mul,unit,Prod.mk.injEq]
      grind
    have right (g : D) : mul g unit = g := by
      rcases g with ⟨a,b,c⟩
      simp only [mul,unit,Prod.mk.injEq]
      grind
    constructor
    · intro eq
      have splitD (x : K) (g : D) : d x g = d x unit + d 0 g := by
        have h := eq x unit 0 g
        rw [bz,cl,left,re,AddCommMonoid.add_zero,AddCommMonoid.add_zero] at h
        exact h
      refine ⟨fun x => d x unit, d 0,splitD,?_,?_,?_⟩
      · intro x y
        have h := eq x unit y unit
        rw [be,cl,left,re,AddCommMonoid.add_zero] at h
        exact h
      · intro g x
        have h := eq 0 g x unit
        rw [cr,right,AddCommMonoid.add_zero,AddCommMonoid.zero_add] at h
        have s := splitD (β g x) g
        grind
      · intro g h
        have t := eq 0 g 0 h
        rw [bz,AddCommMonoid.zero_add,AddCommMonoid.zero_add] at t
        exact (splitD (c g h) (mul g h)).symm.trans t
    · rintro ⟨F,a,hd,hf,he,ha⟩ x g y h
      rw [hd,hf,hf,he,hd,hd,ra]
      have := ha g h
      grind
