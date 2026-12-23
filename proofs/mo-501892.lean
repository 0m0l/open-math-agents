import OMAStatements.S_mo_501892

namespace MixedBraid

open OMA.S_mo_501892 Equiv Set Subgroup

variable {n : ℕ}

private lemma relEq {a b : FreeGroup (Names n)} (h : Rel n (a*b⁻¹)) :
    PresentedGroup.mk (relators n) a = PresentedGroup.mk (relators n) b := by
  apply mul_inv_eq_one.mp
  simpa only [map_mul, map_inv] using (PresentedGroup.one_of_mem (rels := relators n) h)

private lemma diag (i : Fin n) : band i i = 1 :=
  PresentedGroup.one_of_mem (.diag i)
private lemma symm (i j : Fin n) : band i j = band j i := relEq (.symm i j)
private lemma ta {i j k : Fin n} (h : i < j) (h' : j < k) :
    band j k * band i j = band i k * band j k := relEq (.triA h h')
private lemma tb {i j k : Fin n} (h : i < j) (h' : j < k) :
    band j k * band i j = band i j * band i k := relEq (.triB h h')
private lemma sep {i j k l : Fin n} (h : i<j) (h' : j<k) (h'' : k<l) :
    band i j * band k l = band k l * band i j := relEq (.disjoint h h' h'')
private lemma nest {i j k l : Fin n} (h : i<j) (h' : j<k) (h'' : k<l) :
    band i l * band j k = band j k * band i l := relEq (.nested h h' h'')

private lemma perm_exists (n : ℕ) : ∃ p : Braid n →* Perm (Fin n),
    ∀ i j, p (band i j) = swap i j := by
  let f := fun ij : Names n => swap ij.1 ij.2
  have h : ∀ r ∈ relators n, FreeGroup.lift f r = 1 := by
    intro r hr
    change Rel n r at hr
    cases hr <;> simp only [letter,map_mul,map_inv,FreeGroup.lift_apply_of, f,mul_inv_eq_one]
    all_goals ext x
    all_goals simp only [Perm.mul_apply,swap_apply_def,Perm.one_apply] <;> grind
  exact ⟨PresentedGroup.toGroup h,fun _ _ => PresentedGroup.toGroup.of h⟩

private lemma spanBands (K : Subgroup (Braid n)) (h : ∀ i j, band i j ∈ K) : K = ⊤ := by
  apply top_unique
  rw [← PresentedGroup.closure_range_of (relators n), Subgroup.closure_le]
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact h i j

private def Adj (i j : Fin n) := i.val+1=j.val

private lemma between (K : Subgroup (Braid n)) {i j : Fin n} (hij : i ≤ j)
    (h : ∀ a b, i ≤ a → b ≤ j → Adj a b → band a b ∈ K) : band i j ∈ K := by
  by_cases e : i=j
  · simpa [e,diag] using K.one_mem
  by_cases e' : Adj i j
  · exact h _ _ le_rfl le_rfl e'
  let k : Fin n := ⟨j.val-1, by omega⟩
  have hk : k.val = j.val-1 := rfl
  have hi : i<k := by unfold Adj at e'; omega
  have hj : k<j := by omega
  have h₁ := between K hi.le (fun a b ha hb hadj => h a b ha (hb.trans hj.le) hadj)
  have h₂ := h k j hi.le le_rfl (by unfold Adj; omega)
  have he : band i j = band k j * band i k * (band k j)⁻¹ :=
    (eq_mul_inv_iff_mul_eq.mpr (ta hi hj).symm)
  rw [he]
  exact K.mul_mem (K.mul_mem h₂ h₁) (K.inv_mem h₂)
termination_by j.val-i.val

private lemma adjSpan (K : Subgroup (Braid n)) (h : ∀ i j, Adj i j → band i j ∈ K) : K = ⊤ := by
  apply spanBands
  intro i j
  rcases le_total i j with hij|hij
  · exact between K hij fun a b _ _ => h a b
  · rw [symm]
    exact between K hij fun a b _ _ => h a b

private def Ad (s b c : Braid n) := s*b=c*s ∨ b*s=s*c

private lemma flipped {s b c : Braid n} (h : Ad s b c) : Ad s c b :=
  h.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)

private lemma adjRule {a b : Fin n} (hadj : Adj a b) (i j : Fin n) :
    Ad (band a b) (band i j) (band (swap a b i) (swap a b j)) := by
  have hab : a<b := by unfold Adj at hadj; omega
  wlog hij : i ≤ j generalizing i j
  · simpa only [symm j i, symm (swap a b j) (swap a b i)] using this j i (le_of_not_ge hij)
  rcases eq_or_lt_of_le hij with rfl|hij
  · simp [Ad,diag]
  by_cases hia : i=a
  · subst i
    rcases lt_trichotomy j b with h|rfl|h
    · unfold Adj at hadj; omega
    · simp [Ad,symm j a]
    · simp only [swap_apply_left, swap_apply_of_ne_of_ne (hab.trans h).ne' h.ne']
      exact Or.inl (tb hab h).symm
  by_cases hib : i=b
  · subst i
    simp only [swap_apply_right,swap_apply_of_ne_of_ne (hab.trans hij).ne' hij.ne']
    exact Or.inr (tb hab hij)
  by_cases hja : j=a
  · subst j
    simp only [swap_apply_left,swap_apply_of_ne_of_ne hia hib]
    exact Or.inl (ta hij hab)
  by_cases hjb : j=b
  · subst j
    have hi : i<a := by unfold Adj at hadj; omega
    simp only [swap_apply_right,swap_apply_of_ne_of_ne hia hib]
    exact flipped (Or.inl (ta hi hab))
  simp only [swap_apply_of_ne_of_ne hia hib,swap_apply_of_ne_of_ne hja hjb]
  apply Or.inl
  rcases lt_or_gt_of_ne hja with h|h
  · exact (sep hij h hab).symm
  rcases lt_or_gt_of_ne hib with h'|h'
  · have hi : i<a := by unfold Adj at hadj; omega
    have hj : b<j := by unfold Adj at hadj; omega
    exact (nest hi hab hj).symm
  · exact sep hab h' hij
private def adjs (n : ℕ) : Set (Braid n) := {s | ∃ i j, Adj i j ∧ s=band i j}
private def squares (n : ℕ) : Set (Braid n) := {s | ∃ i j : Fin n, s=band i j ^ 2}
private abbrev P (n : ℕ) := Subgroup.closure (squares n)

private lemma allAdj (g : Braid n) : g ∈ closure (adjs n) := by
  rw [adjSpan _ (fun i j h => subset_closure (show band i j ∈ adjs n from ⟨i,j,h,rfl⟩))]
  trivial
private lemma sq (i j : Fin n) : band i j ^ 2 ∈ P n :=
  subset_closure (show band i j ^ 2 ∈ squares n from ⟨i,j,rfl⟩)

private lemma transport (H : Subgroup (Braid n)) {g s t u : Braid n}
    (hs : g*s^2*g⁻¹ ∈ H) (hu : g*u^2*g⁻¹ ∈ H) (h : Ad s t u) :
    (g*s)*t^2*(g*s)⁻¹ ∈ H ∧ (g*s⁻¹)*t^2*(g*s⁻¹)⁻¹ ∈ H := by
  rcases h with h|h
  · have ht : t=s⁻¹*(u*s) := eq_inv_mul_iff_mul_eq.mpr h
    rw [ht]
    constructor
    · convert hu using 1 <;> simp only [pow_two] <;> group
    · convert H.mul_mem (H.mul_mem (H.inv_mem hs) hu) hs using 1 <;> simp only [pow_two] <;> group
  · have ht : t=(s*u)*s⁻¹ := eq_mul_inv_iff_mul_eq.mpr h
    rw [ht]
    constructor
    · convert H.mul_mem (H.mul_mem hs hu) (H.inv_mem hs) using 1 <;> simp only [pow_two] <;> group
    · convert hu using 1 <;> simp only [pow_two] <;> group

private lemma normalP : (P n).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  apply (Subgroup.le_normalizer_closure_iff).mpr
  rintro g hg e ⟨i,j,rfl⟩
  clear hg
  have allSq : ∀ a b : Fin n, g*band a b^2*g⁻¹ ∈ P n := by
    induction (allAdj g) using Subgroup.closure_induction_right with
    | one => simpa using sq (n := n)
    | mul_right z _ s hs ih =>
      obtain ⟨a,b,hab,rfl⟩ := hs
      intro i j
      exact (transport _ (ih a b) (ih _ _) (adjRule hab i j)).1
    | mul_inv_cancel z _ s hs ih =>
      obtain ⟨a,b,hab,rfl⟩ := hs
      intro i j
      exact (transport _ (ih a b) (ih _ _) (adjRule hab i j)).2
  exact allSq i j

private lemma sameBlock (c : Fin n → ℕ) (hc : Monotone c) {i j : Fin n}
    (hij : i ≤ j) (hs : c i=c j) : band i j ∈ closure (generators c) := by
  apply between _ hij
  intro a b ha hb hadj
  apply Subgroup.subset_closure
  apply Or.inl
  have hab : a≤b := by unfold Adj at hadj; omega
  exact ⟨a,b,hadj,by have := hc ha; have := hc hb; have := hc hab; omega,rfl⟩

private lemma allTwists (c : Fin n → ℕ) (hc : Monotone c) (i j : Fin n) :
    band i j ^ 2 ∈ closure (generators c) := by
  classical
  wlog hij : i ≤ j generalizing i j
  · rw [symm]; exact this j i (le_of_not_ge hij)
  by_cases he : c i = c j
  · exact pow_mem (sameBlock c hc hij he) _
  have hlt : c i < c j := lt_of_le_of_ne (hc hij) he
  let A := Finset.univ.filter (fun t => c t=c i)
  let B := Finset.univ.filter (fun t => c t=c j)
  have hi : i∈A := by simp [A]
  have hj : j∈B := by simp [B]
  let a := A.max' ⟨i,hi⟩
  let b := B.min' ⟨j,hj⟩
  have ha : c a=c i := (Finset.mem_filter.mp (A.max'_mem _)).2
  have hb : c b=c j := (Finset.mem_filter.mp (B.min'_mem _)).2
  have hia : i ≤ a := Finset.le_max' _ _ hi
  have hbj : b ≤ j := Finset.min'_le _ _ hj
  have hab : a<b := by by_contra! h; have := hc h; omega
  let H := closure (generators c)
  have hbase : band a b ^ 2 ∈ H := by
    apply Subgroup.subset_closure
    exact Or.inr ⟨a,b,by omega,
      fun x hx => Finset.le_max' A x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.trans ha⟩),
      fun x hx => Finset.min'_le B x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.trans hb⟩),rfl⟩
  have hleft : band i b ^ 2 ∈ H := by
    rcases eq_or_lt_of_le hia with e|hlt'
    · simpa [e] using hbase
    have hh := sameBlock c hc hia ha.symm
    have e := tb hlt' hab
    have ee : band i b = (band i a)⁻¹ * (band a b * band i a) := eq_inv_mul_iff_mul_eq.mpr e.symm
    rw [ee]
    convert H.mul_mem (H.mul_mem (H.inv_mem hh) hbase) hh using 1 <;> simp only [pow_two] <;> group
  rcases eq_or_lt_of_le hbj with e|hlt'
  · simpa [e] using hleft
  have hh := sameBlock c hc hbj hb
  have e := ta (lt_of_le_of_lt hia hab) hlt'
  have ee : band i j = (band b j * band i b) * (band b j)⁻¹ := eq_mul_inv_iff_mul_eq.mpr e.symm
  rw [ee]
  convert H.mul_mem (H.mul_mem hh hleft) (H.inv_mem hh) using 1 <;> simp only [pow_two] <;> group
section Permutation

variable {I G : Type*} [DecidableEq I] [Group G] (b : I → I → G) (p : G →* Perm I)
private def within (S : Finset I) : Subgroup G :=
  closure {g | ∃ i ∈ S, ∃ j ∈ S, g=b i j}

private lemma fixes (hp : ∀ i j, p (b i j)=swap i j) (A : Finset I) {t : I} (ht : t ∉ A)
    {g : G} (hg : g ∈ within b A) : p g t=t := by
  let K := (MulAction.stabilizer (Perm I) t).comap p
  have hh : within b A ≤ K := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,hi,j,hj,rfl⟩
    change p (b i j) t=t
    have hn₁ : t≠i := by exact fun e => ht (e.symm ▸ hi)
    have hn₂ : t≠j := by exact fun e => ht (e.symm ▸ hj)
    rw [hp,swap_apply_of_ne_of_ne hn₁ hn₂]
  exact hh hg

private lemma swap_factor (hs : ∀ i j, b i j=b j i) (hd : ∀ i, b i i=1)
    (hi : ∀ i j, b i j * b i j=1) (hp : ∀ i j, p (b i j)=swap i j)
    (hc : ∀ g i j, g*b i j=b (p g i) (p g j)*g)
    (A : Finset I) (a : I) {g : G} (hg : g∈within b (insert a A)) :
    ∃ h ∈ within b A, ∃ i ∈ insert a A, g=h*b a i := by
  classical
  let D := fun g => ∃ h ∈ within b A, ∃ i ∈ insert a A, g=h*b a i
  have internal (i j : I) (h : i∈A) (h' : j∈A) : b i j ∈ within b A :=
    Subgroup.subset_closure ⟨i,h,j,h',rfl⟩
  have pivot {z : G} (hz : D z) (y : I) (hy : y ∈ insert a A) : D (z*b a y) := by
    obtain ⟨h,hh,i,hii,rfl⟩ := hz
    by_cases hya : y=a
    · subst y
      exact ⟨h,hh,i,hii,by simp [hd]⟩
    by_cases hia : i=a
    · subst i
      exact ⟨h,hh,y,hy,by simp [hd]⟩
    by_cases hiy : i=y
    · subst y
      exact ⟨h,hh,a,Finset.mem_insert_self .., by simp [mul_assoc,hi,hd]⟩
    have hcon := hc (b a i) a y
    rw [hp,swap_apply_left,swap_apply_of_ne_of_ne hya (Ne.symm hiy)] at hcon
    exact ⟨h*b i y, (within b A).mul_mem hh (internal _ _ (Finset.mem_of_mem_insert_of_ne hii hia)
      (Finset.mem_of_mem_insert_of_ne hy hya)),i,hii,by simp [mul_assoc,hcon]⟩
  have step {z : G} (hz : D z) (x y : I) (hx : x∈insert a A) (hy : y∈insert a A) :
      D (z*b x y) := by
    by_cases hxa : x=a
    · subst x; exact pivot hz y hy
    by_cases hya : y=a
    · subst y; rw [hs x a]; exact pivot hz x hx
    obtain ⟨h,hh,i,hii,rfl⟩ := hz
    let s := swap x y
    have hcon := hc (b x y) a (s i)
    rw [hp,swap_apply_of_ne_of_ne (Ne.symm hxa) (Ne.symm hya)] at hcon
    simp [s] at hcon
    refine ⟨h*b x y,(within b A).mul_mem hh (internal _ _ (Finset.mem_of_mem_insert_of_ne hx hxa)
      (Finset.mem_of_mem_insert_of_ne hy hya)),s i,?_,?_⟩
    · simp only [s,swap_apply_def]
      split_ifs <;> assumption
    · simpa [s,mul_assoc] using congrArg (h*·) hcon.symm
  change D g
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨1,(within b A).one_mem,a,Finset.mem_insert_self ..,by simp [hd]⟩
  | mul_right z _ s hmem ih =>
    obtain ⟨i,hii,j,hjj,rfl⟩ := hmem
    exact step ih i j hii hjj
  | mul_inv_cancel z _ s hmem ih =>
    obtain ⟨i,hii,j,hjj,rfl⟩ := hmem
    rw [show (b i j)⁻¹=b i j from inv_eq_of_mul_eq_one_right (hi i j)]
    exact step ih i j hii hjj

private lemma noKernel (hs : ∀ i j, b i j=b j i) (hd : ∀ i, b i i=1)
    (hi : ∀ i j, b i j * b i j=1) (hp : ∀ i j, p (b i j)=swap i j)
    (hc : ∀ g i j, g*b i j=b (p g i) (p g j)*g)
    (A : Finset I) {g : G} (hg : g∈within b A) (hpg : p g=1) : g=1 := by
  classical
  induction A using Finset.induction_on generalizing g with
  | empty =>
    simpa [within] using hg
  | insert a A ha ih =>
    obtain ⟨h,hh,i,_,he⟩ := swap_factor b p hs hd hi hp hc A a hg
    have eqi : a=i := by
      have e := congrArg (fun t : Perm I => t i) hpg
      simpa only [he,map_mul,hp,Perm.mul_apply,swap_apply_right,fixes b p hp A ha hh,
        Perm.one_apply] using e
    rw [← eqi,hd,mul_one] at he
    exact ih (he ▸ hh) hpg

end Permutation
private lemma kernel (p : Braid n →* Perm (Fin n)) (hp : ∀ i j, p (band i j)=swap i j)
    {g : Braid n} (hg : p g=1) : g ∈ P n := by
  letI : (P n).Normal := normalP
  let q := QuotientGroup.mk' (P n)
  let b := fun i j : Fin n => q (band i j)
  have hker : P n ≤ p.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro x ⟨i,j,rfl⟩
    simp [MonoidHom.mem_ker, hp,pow_two]
  let f := QuotientGroup.lift (P n) p hker
  have hf (x : Braid n) : f (q x)=p x := rfl
  have hfband (i j : Fin n) : f (b i j)=swap i j := hp i j
  have hinv (i j : Fin n) : b i j*b i j=1 := by
    change q (band i j)*q (band i j)=1
    rw [← map_mul, ← pow_two]
    exact (QuotientGroup.eq_one_iff _).mpr (sq i j)
  have rule (x : Braid n) : ∀ i j, q x*b i j=b (p x i) (p x j)*q x := by
    induction (allAdj x) using Subgroup.closure_induction with
    | mem z hs =>
      obtain ⟨a,c,hac,rfl⟩ := hs
      intro i j
      rw [hp]
      change b a c*b i j = b (swap a c i) (swap a c j)*b a c
      rcases adjRule hac i j with h|h
      · exact congrArg q h
      · have he : b i j * b a c = b a c * b (swap a c i) (swap a c j) := congrArg q h
        calc
          _ = b a c * (b i j * b a c) * b a c := by simp [mul_assoc,hinv]
          _ = _ := by rw [he,← mul_assoc (b a c) (b a c),hinv]; simp
    | one => simp
    | mul x y _ _ hx hy =>
      intro i j
      simp only [map_mul,Perm.mul_apply]
      rw [mul_assoc,hy,← mul_assoc,hx,mul_assoc]
    | inv x _ hx =>
      intro i j
      have he := hx ((p x)⁻¹ i) ((p x)⁻¹ j)
      simp at he
      simp only [map_inv]
      calc
        _ = (q x)⁻¹ * (b i j*q x) * (q x)⁻¹ := by group
        _ = _ := by rw [← he, ← mul_assoc, inv_mul_cancel, one_mul]; rfl
  have qall (x : Braid n) : q x ∈ within b Finset.univ := by
    have topK : (within b Finset.univ).comap q = ⊤ := by
      apply spanBands
      intro i j
      exact Subgroup.subset_closure (show ∃ i'∈(Finset.univ : Finset (Fin n)),
        ∃ j'∈(Finset.univ : Finset (Fin n)), b i j=b i' j' from
          ⟨i,Finset.mem_univ _,j,Finset.mem_univ _,rfl⟩)
    change x ∈ (within b Finset.univ).comap q
    rw [topK]
    trivial
  apply (QuotientGroup.eq_one_iff g).mp
  exact noKernel b f (fun i j => congrArg q (symm i j))
    (fun i => by simp [b,diag]) hinv hfband
    (fun x => by obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (P n) x; exact rule t)
    Finset.univ (qall g) (hg : f (q g)=1)

private def colored {I : Type*} (c : I → ℕ) : Subgroup (Perm I) where
  carrier := {g | ∀ i, c (g i)=c i}
  one_mem' := by simp
  mul_mem' := by intro x y hx hy i; exact (hx (y i)).trans (hy i)
  inv_mem' := by intro x hx i; simpa using (hx (x⁻¹ i)).symm

private lemma mixed (p : Braid n →* Perm (Fin n)) (hp : ∀ i j, p (band i j)=swap i j)
    (c : Fin n → ℕ) (hc : Monotone c) (g : Braid n) :
    (∀ i, c (p g i)=c i) ↔ g ∈ closure (generators c) := by
  let H := Subgroup.closure (generators c)
  have toMixed : H ≤ (colored c).comap p := by
    apply (Subgroup.closure_le _).mpr
    rintro x (⟨i,j,hij,hc',rfl⟩|⟨i,j,_,_,_,rfl⟩)
    · intro k
      change c (p (band i j) k)=c k
      rw [hp,swap_apply_def]
      split_ifs <;> grind
    · simp [MonoidHom.mem_ker,hp,Subgroup.mem_comap,pow_two]
  refine ⟨?_, fun h => toMixed h⟩
  intro hg
  let T : Set (Perm (Fin n)) := {x | ∃ i j, i≠j ∧ c i=c j ∧ x=swap i j}
  have inT : p g ∈ Subgroup.closure T := by
    apply (mem_closure_isSwap (S := T) (by rintro _ ⟨i,j,h,_,rfl⟩; exact ⟨i,j,h,rfl⟩)).mpr
    refine ⟨Set.toFinite _,?_⟩
    intro i
    by_cases he : i=p g i
    · rw [← he]; exact MulAction.mem_orbit_self _
    · have hswap : swap i (p g i) ∈ Subgroup.closure T :=
        Subgroup.subset_closure (show swap i (p g i) ∈ T from ⟨i,p g i,he,(hg i).symm,rfl⟩)
      exact ⟨⟨_,hswap⟩,swap_apply_left ..⟩
  have hmap : Subgroup.closure T ≤ H.map p := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,j,_,hij,rfl⟩
    refine ⟨band i j,?_,hp i j⟩
    rcases le_total i j with h|h
    · exact sameBlock c hc h hij
    · rw [symm]; exact sameBlock c hc h hij.symm
  obtain ⟨k,hk,hkg⟩ := hmap inT
  have hk₀ := kernel p hp (g := g*k⁻¹) (by simp [← hkg])
  have sub : P n ≤ H := (Subgroup.closure_le _).mpr (by
    rintro x ⟨i,j,rfl⟩; exact allTwists c hc i j)
  simpa using H.mul_mem (sub hk₀) hk


private abbrev Track (n : ℕ) := Fin n × Fin n × ℤ

private def inc (i j r s : Fin n) : ℤ :=
  if r=min i j ∧ min i j < s ∧ s ≤ max i j then 1
  else if r=max i j ∧ min i j < s ∧ s < max i j then -1 else 0

private def act (i j : Fin n) : Perm (Track n) where
  toFun z := (swap i j z.1, swap i j z.2.1, z.2.2 + inc i j z.1 z.2.1)
  invFun z := (swap i j z.1, swap i j z.2.1, z.2.2 - inc i j (swap i j z.1) (swap i j z.2.1))
  left_inv := by rintro ⟨r,s,k⟩; simp
  right_inv := by rintro ⟨r,s,k⟩; simp

private lemma act_eq (i j r s : Fin n) (k : ℤ) :
    act i j (r,s,k)=(swap i j r,swap i j s,k+inc i j r s) := rfl

set_option maxHeartbeats 2200000 in
private lemma traceRep (n : ℕ) : ∃ l : Braid n →* Perm (Track n),
    ∀ i j, l (band i j)=act i j := by
  let f := fun ij : Names n => act ij.1 ij.2
  have h : ∀ r ∈ relators n, FreeGroup.lift f r = 1 := by
    intro r hr
    change Rel n r at hr
    cases hr <;> simp only [letter,map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one,f]
    case symm i j =>
      apply Equiv.ext
      rintro ⟨r,s,k⟩
      simp only [act_eq,inc,swap_comm j i,min_comm j i,max_comm j i]
    all_goals apply Equiv.ext; rintro ⟨r,s,k⟩
    all_goals simp only [Perm.mul_apply,Perm.one_apply,act_eq,Prod.mk.injEq,inc]
    all_goals simp (disch := omega) only [min_eq_left,max_eq_right,swap_apply_def]
    all_goals grind (splits := 80)
  exact ⟨PresentedGroup.toGroup h,fun _ _ => PresentedGroup.toGroup.of h⟩

private lemma twice {i j : Fin n} (hij : i<j) (r s : Fin n) (k : ℤ) :
    (act i j ^ 2) (r,s,k) = (r,s,k+if (r=i ∧ s=j) ∨ (r=j ∧ s=i) then 1 else 0) := by
  simp only [pow_two,Perm.mul_apply,act_eq,Prod.mk.injEq, inc,min_eq_left hij.le,max_eq_right hij.le]
  simp only [swap_apply_def]
  grind (splits := 80)

private lemma essential (c : Fin n → ℕ) (hc : Monotone c) (a b : Fin n) (hab : c a<c b) :
    band a b^2 ∉ closure (omitPair c a b) := by
  obtain ⟨l,hl⟩ := traceRep n
  let good := fun z : Track n => c z.1=c a ∧ c z.2.1=c b ∧ z.2.2=0
  let K : Subgroup (Perm (Track n)) := {
    carrier := {p | ∀ z, good (p z) ↔ good z}
    one_mem' := by simp
    mul_mem' := by intro x y hx hy z; exact (hx (y z)).trans (hy z)
    inv_mem' := by intro x hx z; simpa using (hx (x⁻¹ z)).symm }
  have sub : closure (omitPair c a b) ≤ K.comap l := by
    apply (Subgroup.closure_le _).mpr
    rintro g (⟨i,j,hadj,hcolor,rfl⟩|⟨i,j,hcol,_,_,hmiss,rfl⟩)
    · change ∀ z, good (l (band i j) z) ↔ good z
      rw [hl]
      rintro ⟨r,s,k⟩
      have hij : i<j := by omega
      have same (x : Fin n) : c (swap i j x)=c x := by simp [swap_apply_def]; split_ifs <;> grind
      simp only [act_eq,good, Prod.fst, Prod.snd, same]
      by_cases hr : c r=c a <;> by_cases hs : c s=c b <;> simp [hr,hs]
      have he : inc i j r s=0 := by
        simp only [inc,min_eq_left hij.le,max_eq_right hij.le]
        split_ifs <;> grind
      simp [he]
    · change ∀ z, good (l (band i j ^ 2) z) ↔ good z
      rw [map_pow,hl]
      rintro ⟨r,s,k⟩
      have hij : i<j := by by_contra! h; have := hc h; omega
      rw [twice hij]
      simp only [good, Prod.fst, Prod.snd]
      split_ifs <;> grind
  intro h
  have H : good (l (band a b^2) (a,b,0)) ↔ good (a,b,0) := sub h _
  rw [map_pow,hl,twice (by by_contra! h; have := hc h; omega)] at H
  simp [good] at H

end MixedBraid

theorem OMA.solution : type_of% @OMA.S_mo_501892.main := by
  refine ⟨?_,fun n => MixedBraid.essential (n := n)⟩
  intro n
  obtain ⟨p,hp⟩ := MixedBraid.perm_exists n
  exact ⟨p,hp,MixedBraid.mixed p hp⟩
