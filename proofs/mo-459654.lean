import OMAStatements.S_mo_459654
import Mathlib

-- Problem: mo-459654
-- Upstream: https://mathoverflow.net/questions/459654
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_459654
namespace OMA.Aux_mo_459654

def fee (a : ℕ) : ℚ := 1 - 1 / (a : ℚ)
def cost (l : List ℕ) : ℚ := (l.map fee).sum

lemma mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : fee a ≤ fee b := by
  unfold fee
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)) _

lemma half (l : List ℕ) (h : ∀ a ∈ l, 2 ≤ a) : (l.length : ℚ) / 2 ≤ cost l := by
  induction l with
  | nil => simp [cost]
  | cons a t ih =>
    simp only [List.forall_mem_cons] at h
    have H := mono (by decide : 0 < 2) h.1
    norm_num [fee] at H
    specialize ih h.2
    unfold cost at *
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    simp only [fee, one_div] at *
    linarith

lemma formula (l : List ℕ) (h : ∀ a ∈ l, 2 ≤ a) :
    0 < muDen l ∧ (branchNum l : ℚ) = muDen l * cost l := by
  induction l with
  | nil => simp [muDen, branchNum, cost]
  | cons a t ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨hp, he⟩ := ih h.2
    have ha : 0 < a := by omega
    refine ⟨Nat.mul_pos ha hp, ?_⟩
    rw [branchNum, muDen, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, he,
      Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_mul]
    simp only [cost, List.map_cons, List.sum_cons, fee, Nat.cast_one]
    field_simp

lemma rh (d : SurfaceGroupActionData) :
    2 * (d.genus : ℚ) - 2 = d.groupOrder * (2 * (d.quotientGenus : ℚ) - 2 + cost d.branchOrders) := by
  obtain ⟨hp, he⟩ := formula _ d.branch_ge_two
  have H := d.riemannHurwitz
  unfold muNum at H
  have E := congrArg (Int.cast : ℤ → ℚ) H
  push_cast at E
  rw [he] at E
  apply mul_right_cancel₀ (show (muDen d.branchOrders : ℚ) ≠ 0 by positivity)
  linear_combination E

lemma sortedList (m : List ℕ) : ∃ l : List ℕ, l.Perm m ∧ l.Pairwise (· ≤ ·) := by
  refine ⟨_, List.mergeSort_perm m (fun a b => decide (a ≤ b)), ?_⟩
  simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by simp; omega) (by simp; omega) m

lemma tri {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hp : 2 < fee a + fee b + fee c) :
    2 + 1/42 < fee a + fee b + fee c ∨ a = 2 ∧ b = 3 ∧ c = 7 := by
  have fa := mono (by decide : 0 < 2) ha
  have fb := mono (by decide : 0 < 2) (ha.trans hab)
  have fc : fee c < 1 := by
    have : 0 < c := by omega
    unfold fee
    exact sub_lt_self _ (by positivity)
  by_cases h : a ≥ 3
  · have hc : 4 ≤ c := by
      by_contra! h'
      have e : a = 3 := by omega
      have f : b = 3 := by omega
      have g : c = 3 := by omega
      norm_num [e,f,g,fee] at hp
    left
    have u := mono (by decide : 0 < 3) h
    have v := mono (by decide : 0 < 3) (h.trans hab)
    have w := mono (by decide : 0 < 4) hc
    norm_num [fee] at u v w ⊢
    linarith
  have ea : a = 2 := by omega
  subst a
  by_cases k : b ≥ 4
  · have hc : 5 ≤ c := by
      by_contra! h'
      have f : b = 4 := by omega
      have g : c = 4 := by omega
      norm_num [f,g,fee] at hp
    left
    have v := mono (by decide : 0 < 4) k
    have w := mono (by decide : 0 < 5) hc
    norm_num [fee] at v w ⊢
    linarith
  have eb : b = 3 := by
    by_contra h'
    have e : b = 2 := by omega
    rw [e] at hp
    norm_num [fee] at hp
    simp only [fee, one_div] at fc
    linarith
  subst b
  rcases lt_trichotomy c 7 with e|e|e
  · have v := mono (by omega : 0 < c) (by omega : c ≤ 6)
    norm_num [fee] at hp v
    linarith
  · exact .inr ⟨rfl,rfl,e⟩
  · left
    have v := mono (by decide : 0 < 8) (by omega : 8 ≤ c)
    norm_num [fee] at v ⊢
    linarith

lemma small (d : SurfaceGroupActionData)
    (low : 2 * (d.quotientGenus : ℚ) - 2 + cost d.branchOrders < 1/2) :
    d.quotientGenus = 0 ∧ 2 < cost d.branchOrders ∧
    ∃ a b c : ℕ, 2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
      (List.Perm [a,b,c] d.branchOrders ∨
       ∃ e : ℕ, c ≤ e ∧ List.Perm [a,b,c,e] d.branchOrders) := by
  have gn : (2 : ℚ) ≤ d.genus := by exact_mod_cast d.genus_ge_two
  have np : (0 : ℚ) < d.groupOrder := by exact_mod_cast d.groupOrder_pos
  have pos : 0 < 2 * (d.quotientGenus : ℚ) - 2 + cost d.branchOrders := by
    apply pos_of_mul_pos_right _ np.le
    rw [← rh]
    linarith
  have hh := half _ d.branch_ge_two
  have z : d.quotientGenus = 0 := by
    by_contra hn
    have q : (1 : ℚ) ≤ d.quotientGenus := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have l : d.branchOrders.length < 1 := by exact_mod_cast (show (d.branchOrders.length : ℚ) < 1 by linarith)
    have el : d.branchOrders = [] := List.length_eq_zero_iff.mp (by omega)
    rw [el, show cost [] = 0 by rfl] at pos
    have nn : (0 : ℚ) ≤ d.branchOrders.length := by positivity
    have u : d.quotientGenus < 2 := by exact_mod_cast (show (d.quotientGenus : ℚ) < 2 by linarith)
    rw [show d.quotientGenus = 1 by omega] at pos
    norm_num at pos
  rw [z, Nat.cast_zero] at pos low
  have cp : 2 < cost d.branchOrders := by linarith
  refine ⟨z, cp, ?_⟩
  obtain ⟨l,p,s⟩ := sortedList d.branchOrders
  have len : l.length < 5 := by
    rw [p.length_eq]
    exact_mod_cast (show (d.branchOrders.length : ℚ) < 5 by linarith)
  have bd : ∀ a ∈ l, 2 ≤ a := fun a ha => d.branch_ge_two a (p.mem_iff.mp ha)
  have upper : cost l ≤ l.length := by
    clear len p s
    induction l with
    | nil => simp [cost]
    | cons a t ih =>
      simp only [List.forall_mem_cons] at bd
      specialize ih bd.2
      have u : fee a ≤ 1 := sub_le_self _ (by positivity)
      simp only [cost, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at *
      linarith
  rw [show cost l = cost d.branchOrders from (p.map fee).sum_eq] at upper
  have lb : 2 < l.length := by exact_mod_cast (cp.trans_le upper)
  match l with
  | a::b::c::t =>
    simp only [List.pairwise_cons, List.forall_mem_cons] at s bd
    refine ⟨a,b,c,bd.1,s.1.1,s.2.1.1,?_⟩
    match t with
    | [] => exact .inl p
    | [e] => exact .inr ⟨e,s.2.2.1 e (by simp),p⟩
    | _::_::_ => simp at len; omega
  | [] | [_] | [_,_] => simp at lb

lemma triplePerm {m : List ℕ} (p : List.Perm [2,3,7] m) : isHurwitzTriple m := by
  have a := p.mem_iff.mp (by simp : 2 ∈ [2,3,7])
  have b := p.mem_iff.mp (by simp : 3 ∈ [2,3,7])
  have c := p.mem_iff.mp (by simp : 7 ∈ [2,3,7])
  have l := p.length_eq
  match m with
  | [x,y,z] =>
    simp at a b c
    unfold isHurwitzTriple
    grind
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at l

lemma four {a b c e : ℕ} (ha : 2 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (ce : c ≤ e)
    (hp : 2 < cost [a,b,c,e]) : 2 + 1/42 < cost [a,b,c,e] := by
  have he : 3 ≤ e := by
    by_contra! h
    norm_num [cost, fee, show a = 2 by omega, show b = 2 by omega,
      show c = 2 by omega, show e = 2 by omega] at hp
  have A := mono (by decide : 0 < 2) ha
  have B := mono (by decide : 0 < 2) (ha.trans ab)
  have C := mono (by decide : 0 < 2) ((ha.trans ab).trans bc)
  have E := mono (by decide : 0 < 3) he
  norm_num [cost,fee] at A B C E ⊢
  linarith

lemma hur (d : SurfaceGroupActionData) :
    d.groupOrder ≤ 84 * (d.genus - 1) ∧
    (d.groupOrder = 84 * (d.genus - 1) ↔ d.quotientGenus = 0 ∧ isHurwitzTriple d.branchOrders) := by
  have H := rh d
  have np : (0 : ℚ) < d.groupOrder := by exact_mod_cast d.groupOrder_pos
  have gn := d.genus_ge_two
  have eq : d.quotientGenus = 0 ∧ isHurwitzTriple d.branchOrders →
      d.groupOrder = 84 * (d.genus - 1) := by
    rintro ⟨z,t⟩
    have v : cost d.branchOrders = 2 + 1/42 := by
      rcases t with t|t|t|t|t|t <;> norm_num [t,cost,fee]
    rw [z,v,Nat.cast_zero] at H
    have e : (d.groupOrder : ℚ) + 84 = 84 * d.genus := by linarith
    have : d.groupOrder + 84 = 84 * d.genus := by exact_mod_cast e
    omega
  by_cases ht : d.quotientGenus = 0 ∧ isHurwitzTriple d.branchOrders
  · exact ⟨(eq ht).le, fun _ => ht, eq⟩
  have strict : 1/42 < 2 * (d.quotientGenus : ℚ) - 2 + cost d.branchOrders := by
    by_contra! h
    obtain ⟨z,hp,a,b,c,ha,ab,bc,p⟩ := small d (by linarith)
    rw [z,Nat.cast_zero] at h
    rcases p with p|⟨e,ce,p⟩
    · rw [← show cost [a,b,c] = cost d.branchOrders from (p.map fee).sum_eq] at h hp
      simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h hp
      rcases tri ha ab bc (by linarith) with u|⟨rfl,rfl,rfl⟩
      · linarith
      exact ht ⟨z,triplePerm p⟩
    · rw [← show cost [a,b,c,e] = cost d.branchOrders from (p.map fee).sum_eq] at h hp
      linarith [four ha ab bc ce hp]
  have e : (d.groupOrder : ℚ) + 84 < 84 * d.genus := by
    linarith [mul_lt_mul_of_pos_left strict np]
  have : d.groupOrder + 84 < 84 * d.genus := by exact_mod_cast e
  exact ⟨by omega, fun _ => by omega, eq⟩

lemma remPerm {a : ℕ} {l m : List ℕ} (p : (a::l).Perm m) :
    ∃ i : Fin m.length, l.Perm (eraseAt m i.val) := by
  have h := p.erase a
  rw [List.erase_cons_head] at h
  suffices ∀ t : List ℕ, a ∈ t → ∃ i : Fin t.length, t.erase a = eraseAt t i.val by
    obtain ⟨i,e⟩ := this m (p.mem_iff.mp (by simp))
    exact ⟨i,e ▸ h⟩
  intro t
  induction t with
  | nil => simp
  | cons b t ih =>
    intro ha
    by_cases e : b = a
    · subst b
      exact ⟨⟨0,by simp⟩,List.erase_cons_head _ _⟩
    obtain ⟨i,hi⟩ := ih (by simpa [Ne.symm e] using ha)
    refine ⟨⟨i.val+1,by simp⟩,?_⟩
    simp [e,hi,eraseAt]

lemma dropDvd {d : SurfaceGroupActionData} (cy : isCyclicSurfaceAction d) (z : d.quotientGenus = 0)
    {a k : ℕ} {l : List ℕ} (p : (a::l).Perm d.branchOrders)
    (h : ∀ b ∈ l, b ∣ k) : d.groupOrder ∣ k := by
  obtain ⟨i,hi⟩ := remPerm p
  rw [← cy.2 z i]
  suffices ∀ t : List ℕ, (∀ b ∈ t, b ∣ k) → listLcm t ∣ k from
    this _ fun b hb => h b (hi.mem_iff.mpr hb)
  intro t
  induction t with
  | nil => exact fun _ => one_dvd _
  | cons b t ih =>
    simp only [List.forall_mem_cons]
    exact fun hb => Nat.lcm_dvd hb.1 (ih hb.2)

lemma cop {d : SurfaceGroupActionData} (cy : isCyclicSurfaceAction d) (z : d.quotientGenus = 0)
    {a b c x y : ℕ} (p : List.Perm [c,a,b] d.branchOrders)
    (hx : d.groupOrder = a*x) (hy : d.groupOrder = b*y) : x.Coprime y := by
  apply Nat.coprime_of_dvd
  rintro k hk ⟨u,hu⟩ ⟨v,hv⟩
  rw [hu,mul_left_comm] at hx
  rw [hv,mul_left_comm] at hy
  have e := Nat.eq_of_mul_eq_mul_left hk.pos (hx.symm.trans hy)
  have dv : d.groupOrder ∣ a*u := dropDvd cy z p (by simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]; exact ⟨dvd_mul_right _ _,⟨v,e⟩,trivial⟩)
  have nn := d.groupOrder_pos
  have le := Nat.le_of_dvd (show 0 < a*u by by_contra! h; rw [show a*u=0 by omega,mul_zero] at hx; omega) dv
  nlinarith [hk.two_le]

lemma prodBound {n x y z : ℕ} (hx : 2*x ≤ n) (hy : 2*y ≤ n) (hz : 2*z ≤ n)
    (px : 0 < x) (py : 0 < y) (pz : 0 < z) (h : x*y*z ≤ n) :
    2*(x+y+z) ≤ n+6 := by
  by_cases a : x = 1
  · rw [a,one_mul] at h
    by_cases b : y = 1
    · omega
    by_cases c : z = 1
    · omega
    nlinarith [show 2 ≤ y by omega,show 2 ≤ z by omega]
  by_cases b : y = 1
  · rw [b,mul_one] at h
    by_cases c : z = 1
    · omega
    nlinarith [show 2 ≤ x by omega,show 2 ≤ z by omega]
  have u : 2 ≤ x := by omega
  have v : 2 ≤ y := by omega
  have w : 2 ≤ x*y := by nlinarith
  nlinarith [Nat.mul_le_mul u v, show 1 ≤ z by omega]

lemma scaleFee {n a x : ℕ} (ha : 2 ≤ a) (h : n = a*x) :
    (n : ℚ)*fee a = n - (x : ℚ) := by
  have : 0 < a := by omega
  rw [h,Nat.cast_mul,fee]
  field_simp

lemma cyclic (d : SurfaceGroupActionData) (cy : isCyclicSurfaceAction d) :
    d.groupOrder ≤ 4*d.genus+2 := by
  by_contra! big
  have gn := d.genus_ge_two
  have np := d.groupOrder_pos
  have N : (0 : ℚ) < d.groupOrder := by positivity
  have B : 4*(d.genus : ℚ)+2 < d.groupOrder := by exact_mod_cast big
  have H := rh d
  obtain ⟨z,_,a,b,c,ha,ab,bc,p⟩ := small d (by
    apply lt_of_mul_lt_mul_left _ N.le
    rw [← H]
    linarith)
  rw [z,Nat.cast_zero] at H
  have hb := ha.trans ab
  have hc := hb.trans bc
  rcases p with p|⟨e,ce,p⟩
  · obtain ⟨x,hx⟩ := cy.1 a (p.mem_iff.mp (by simp))
    obtain ⟨y,hy⟩ := cy.1 b (p.mem_iff.mp (by simp))
    obtain ⟨w,hw⟩ := cy.1 c (p.mem_iff.mp (by simp))
    have q : List.Perm [b,a,c] d.branchOrders := (List.Perm.swap _ _ _).trans p
    have r : List.Perm [c,a,b] d.branchOrders :=
      (List.Perm.swap _ _ _).trans ((List.Perm.cons a (List.Perm.swap _ _ _)).trans p)
    have xy := cop cy z r hx hy
    have xw := cop cy z q hx hw
    have yw := cop cy z p hy hw
    have dx : x ∣ d.groupOrder := hx.symm ▸ dvd_mul_left _ _
    have dy : y ∣ d.groupOrder := hy.symm ▸ dvd_mul_left _ _
    have dw : w ∣ d.groupOrder := hw.symm ▸ dvd_mul_left _ _
    have dv := (Nat.coprime_mul_iff_left.mpr ⟨xw,yw⟩).mul_dvd_of_dvd_of_dvd
      (xy.mul_dvd_of_dvd_of_dvd dx dy) dw
    have bound := prodBound ((Nat.mul_le_mul_right x ha).trans hx.ge)
      ((Nat.mul_le_mul_right y hb).trans hy.ge) ((Nat.mul_le_mul_right w hc).trans hw.ge)
      (Nat.pos_of_dvd_of_pos dx np) (Nat.pos_of_dvd_of_pos dy np) (Nat.pos_of_dvd_of_pos dw np)
      (Nat.le_of_dvd np dv)
    have L : 2*((x : ℚ)+y+w) ≤ d.groupOrder+6 := by exact_mod_cast bound
    rw [← show cost [a,b,c] = cost d.branchOrders from (p.map fee).sum_eq] at H
    simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at H
    linarith [scaleFee ha hx,scaleFee hb hy,scaleFee hc hw]
  · have low : cost [a,b,c,e] < 5/2 := by
      rw [show cost [a,b,c,e] = cost d.branchOrders from (p.map fee).sum_eq]
      apply lt_of_mul_lt_mul_left _ N.le
      linarith
    have eb : b = 2 := by
      by_contra hn
      have k : 3 ≤ b := by omega
      have A := mono (by decide : 0 < 2) ha
      have C := mono (by decide : 0 < 3) k
      have D := mono (by decide : 0 < 3) (k.trans bc)
      have E := mono (by decide : 0 < 3) ((k.trans bc).trans ce)
      norm_num [cost,fee] at A C D E low
      linarith
    have ea : a = 2 := by omega
    subst a b
    have q : List.Perm [c,2,2,e] d.branchOrders :=
      (List.Perm.swap _ _ _).trans ((List.Perm.cons 2 (List.Perm.swap _ _ _)).trans p)
    have r : List.Perm [e,2,2,c] d.branchOrders :=
      (List.Perm.swap _ _ _).trans ((List.Perm.cons 2 (List.Perm.swap _ _ _)).trans
        ((List.Perm.cons 2 (List.Perm.cons 2 (List.Perm.swap _ _ _))).trans p))
    have aux : ∀ t : ℕ, 2 ≤ t → d.groupOrder ∣ 2*t →
        (d.groupOrder : ℚ)-2 ≤ d.groupOrder * fee t := by
      intro t ht dv
      have tp : 0 < t := by omega
      have le : (d.groupOrder : ℚ) ≤ 2*t := by exact_mod_cast Nat.le_of_dvd (by positivity) dv
      unfold fee
      rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
      linarith [(div_le_iff₀ (by positivity : (0 : ℚ) < t)).mpr le]
    have C := aux c hc (dropDvd cy z r (by simp))
    have E := aux e (hc.trans ce) (dropDvd cy z q (by simp))
    rw [← show cost [2,2,c,e] = cost d.branchOrders from (p.map fee).sum_eq] at H
    simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      show fee 2 = 1/2 by norm_num [fee]] at H
    have G : (2 : ℚ) ≤ d.genus := by exact_mod_cast gn
    linarith

lemma sharp (g : ℕ) (hg : 2 ≤ g) :
    ∃ d : SurfaceGroupActionData, d.genus = g ∧ d.groupOrder = 4*g+2 ∧
    isCyclicSurfaceAction d ∧ rankKG0 d.branchOrders = 6*g+4 ∧ rankKG1 d.quotientGenus = 0 := by
  have b : 2*g+1 ∣ 4*g+2 := ⟨2,by ring⟩
  have a : 2 ∣ 4*g+2 := ⟨2*g+1,by ring⟩
  have h : Nat.lcm 2 (2*g+1) = 4*g+2 := by
    rw [(Nat.coprime_two_left.mpr ⟨g,rfl⟩).lcm_eq_mul]
    ring
  have u : ∀ t : ℕ, t ∣ 4*g+2 → Nat.lcm t (4*g+2) = 4*g+2 :=
    fun t ht => Nat.dvd_antisymm (Nat.lcm_dvd ht dvd_rfl) (Nat.dvd_lcm_right _ _)
  let d : SurfaceGroupActionData := {
    genus := g
    genus_ge_two := hg
    groupOrder := 4*g+2
    groupOrder_pos := by omega
    quotientGenus := 0
    branchOrders := [2,2*g+1,4*g+2]
    branch_ge_two := by simp; omega
    riemannHurwitz := by
      simp only [muDen,branchNum,muNum]
      rw [show 4*g+2-1 = 4*g+1 by omega, show 2*g+1-1 = 2*g by omega]
      norm_num
      ring }
  refine ⟨d,rfl,rfl,⟨?_,?_⟩,?_,rfl⟩
  · simp [d,a,b]
  · intro _ i
    change Fin 3 at i
    fin_cases i <;> simp [d,listLcm,eraseAt,u _ a,u _ b,h]
  · simp [rankKG0,isotropyExcess,d]
    omega

lemma splitSum (n : ℕ) (hn : 1 ≤ n) :
    ∃ T : (Fin n → ℤ) →+ (Fin (n-1) → ℤ),
      ∀ (c : ℤ) (v : Fin (n-1) → ℤ), ∃! f : Fin n → ℤ, finSum f = c ∧ T f = v := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨⟨⟨fun f i => f i.succ, rfl⟩,fun _ _ => rfl⟩,?_⟩
    intro c v
    change Fin n → ℤ at v
    refine ⟨Fin.cons (c - finSum v) v,⟨?_,?_⟩,?_⟩
    · simp [finSum]
    · funext i
      change Fin.cons (α := fun _ : Fin (n+1) => ℤ) (c - finSum v) v i.succ = v i
      simp
    · rintro f ⟨hf,ht⟩
      change (fun i : Fin n => f i.succ) = v at ht
      rw [finSum,ht] at hf
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]
        exact eq_sub_of_add_eq hf
      · rw [Fin.cons_succ]
        exact congrFun ht j

lemma evenPart (r : ℕ) (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i) :
    Function.Surjective (mvEvenMap r m) ∧
    Nonempty ((mvEvenMap r m).ker ≃+ (Int × ((i : Fin r) → Fin (m i - 1) → Int))) := by
  choose T ht using fun i => splitSum (m i) (by have := hm i; omega)
  constructor
  · intro y
    choose f hf using fun i => (ht i (-y i) 0).exists
    refine ⟨(0,f),?_⟩
    funext i
    change 0 - finSum (f i) = y i
    rw [(hf i).1]
    omega
  let F : (mvEvenMap r m).ker →+ (ℤ × ((i : Fin r) → Fin (m i - 1) → ℤ)) := {
    toFun := fun x => (x.val.1,fun i => T i (x.val.2 i))
    map_zero' := by
      refine Prod.ext rfl ?_
      funext i
      exact map_zero (T i)
    map_add' := by
      intro x y
      refine Prod.ext rfl ?_
      funext i
      exact map_add (T i) _ _ }
  have eqs (x : (mvEvenMap r m).ker) (i : Fin r) : finSum (x.val.2 i) = x.val.1 := by
    have e := congrFun (AddMonoidHom.mem_ker.mp x.property) i
    exact (sub_eq_zero.mp e).symm
  refine ⟨AddEquiv.ofBijective F ⟨?_,?_⟩⟩
  · intro x y e
    have e1 : x.val.1 = y.val.1 := (congrArg Prod.fst e : (F x).1 = (F y).1)
    apply Subtype.ext
    refine Prod.ext e1 ?_
    funext i
    exact (ht i y.val.1 (T i (y.val.2 i))).unique
      ⟨(eqs x i).trans e1,congrFun (congrArg Prod.snd e) i⟩ ⟨eqs y i,rfl⟩
  · rintro ⟨c,v⟩
    choose f hf using fun i => (ht i c (v i)).exists
    have mem : (c,f) ∈ (mvEvenMap r m).ker := by
      apply AddMonoidHom.mem_ker.mpr
      funext i
      exact sub_eq_zero.mpr (hf i).1.symm
    exact ⟨⟨(c,f),mem⟩,Prod.ext rfl (funext fun i => (hf i).2)⟩

lemma sumEq {n : ℕ} (f : Fin n → ℤ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum,Fin.sum_univ_succ,ih]; rfl

lemma sumLast {n : ℕ} (f : Fin (n+1) → ℤ) :
    coordSum (n+1) f = finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  change finSum f = _
  rw [sumEq,sumEq,Fin.sum_univ_castSucc]

lemma oddPart (h n : ℕ) :
    Nonempty ((mvOddMap h (n+1)).ker ≃+ (Fin (2*h) → ℤ)) ∧
    Function.Surjective (coordSum (n+1)) ∧
    (∀ y : Fin (n+1) → ℤ, coordSum (n+1) y = 0 ↔ ∃ x, mvOddMap h (n+1) x = y) := by
  let M := mvOddMap h (n+1)
  have init (x : (Fin (2*h) → ℤ) × (Fin n → ℤ)) (i : Fin n) :
      M x i.castSucc = x.2 i := by
    change (if hi : i.val < n then x.2 ⟨i.val,hi⟩ else -finSum x.2) = _
    rw [dif_pos i.isLt]
  have last (x : (Fin (2*h) → ℤ) × (Fin n → ℤ)) :
      M x (Fin.last n) = -finSum x.2 := by
    change (if hi : n < n then x.2 ⟨n,hi⟩ else -finSum x.2) = _
    rw [dif_neg (lt_irrefl _)]
  have km (x : (Fin (2*h) → ℤ) × (Fin n → ℤ)) : x ∈ M.ker ↔ x.2 = 0 := by
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro hx
      funext i
      rw [← init x i,hx]
      rfl
    · intro hx
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [last,hx,sumEq]
        simp
      · rw [init,hx]
        rfl
  let F : M.ker →+ (Fin (2*h) → ℤ) := {
    toFun := fun x => x.val.1
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  refine ⟨⟨AddEquiv.ofBijective F ⟨?_,?_⟩⟩,?_,?_⟩
  · intro x y he
    exact Subtype.ext (Prod.ext he (((km _).mp x.property).trans ((km _).mp y.property).symm))
  · intro v
    exact ⟨⟨(v,0),(km _).mpr rfl⟩,rfl⟩
  · intro c
    obtain ⟨T,ht⟩ := splitSum (n+1) (by omega)
    obtain ⟨f,hf⟩ := (ht c 0).exists
    exact ⟨f,hf.1⟩
  · intro y
    rw [sumLast]
    constructor
    · intro hy
      let x : (Fin (2*h) → ℤ) × (Fin n → ℤ) := (0,fun i => y i.castSucc)
      refine ⟨x,?_⟩
      change M x = y
      funext i
      refine Fin.lastCases ?_ (fun j => init x j) i
      rw [last]
      exact neg_eq_of_add_eq_zero_right hy
    · rintro ⟨x,rfl⟩
      change finSum (fun i : Fin n => M x i.castSucc) + M x (Fin.last n) = 0
      simp only [init,last,add_neg_cancel]

end OMA.Aux_mo_459654

open OMA.Aux_mo_459654

theorem OMA.solution : type_of% @OMA.S_mo_459654.main := by
  refine ⟨hur,⟨cyclic,sharp⟩,?_,?_,?_⟩
  · intro h r hr m hm
    obtain ⟨s,e⟩ := evenPart r m hm
    refine ⟨s,e,?_⟩
    cases r with
    | zero => omega
    | succ n => exact oddPart h n
  · intro h m
    simp [rankKG0,rankKG1,bredonEulerChar]
    ring
  · intro m t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
