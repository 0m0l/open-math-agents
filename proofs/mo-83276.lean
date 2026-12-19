import OMAStatements.S_mo_83276

namespace OMA.RectProb

open OMA.S_mo_83276 Finset

private noncomputable def bad {n : ℕ} (s : Finset (Rect n)) := by
  classical
  exact s.filter fun r => ¬Small (s.erase r) r

private theorem small_mem {n : ℕ} {s : Finset (Rect n)} {r : Rect n} (h : r∈s) : Small s r := by
  exact ⟨{r},fun _ => 1,Finset.singleton_subset_iff.mpr h,by simp,by simp⟩

private theorem badBound {n : ℕ} (s : Finset (Rect n)) : (bad s).card ≤ n^2 := by
  classical
  have ind : LinearIndepOn ℝ vec (bad s : Set (Rect n)) := by
    apply linearIndepOn_iff'.mpr
    intro t c sub rel i hi
    by_contra ne
    obtain ⟨r,hr,mx⟩ := t.exists_max_image (fun j => |c j|) ⟨i,hi⟩
    have hp : 0 < |c r| := (abs_pos.mpr ne).trans_le (mx i hi)
    have nz := abs_pos.mp hp
    have hb : r ∈ bad s := sub hr
    have no := (mem_filter.mp hb).2
    apply no
    refine ⟨t.erase r,fun j => -(c r)⁻¹*c j,?_,?_,?_⟩
    · intro j hj
      obtain ⟨neq,mem⟩ := mem_erase.mp hj
      exact mem_erase.mpr ⟨neq,(mem_filter.mp (show j∈bad s from sub mem)).1⟩
    · intro j hj
      rw [abs_mul,abs_neg,abs_inv,inv_mul_eq_div,div_le_one hp]
      exact mx j (mem_of_mem_erase hj)
    · have eq := sum_erase_add t (fun j => c j • vec j) hr
      rw [rel] at eq
      have key : ∑ j∈t.erase r, c j • vec j = -(c r • vec r) := eq_neg_of_add_eq_zero_left eq
      simp_rw [mul_smul]; rw [← Finset.smul_sum,key,smul_neg,← mul_smul]
      simp [nz]
  have z := ind.linearIndependent.fintype_card_le_finrank
  simpa [Space,Module.finrank_pi,pow_two] using z

private def mkE {n : ℕ} (a b : Fin n) (h : a≠b) : Edge n :=
  if p : a<b then ⟨(a,b),p⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt p) h.symm⟩

private theorem mkComm {n : ℕ} (a b : Fin n) (h : a≠b) : mkE a b h=mkE b a h.symm := by
  unfold mkE
  split <;> split <;> first | rfl | omega

private def move {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  mkE (σ e.val.1) (σ e.val.2) (σ.injective.ne e.property.ne)

private theorem moveMk {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) (h : a≠b) :
    move σ (mkE a b h) = mkE (σ a) (σ b) (σ.injective.ne h) := by
  unfold mkE
  split
  · rfl
  · exact mkComm .. 

private theorem moveInv {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    move σ.symm (move σ e) = e := by
  unfold move
  change move σ.symm (mkE _ _ _) = _
  rw [moveMk]
  apply Subtype.ext
  simp [mkE,e.property]

private def edgeEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) :=
  ⟨move σ,move σ.symm,moveInv σ,moveInv σ.symm⟩

private def signE {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : ℝ :=
  if σ e.val.1 < σ e.val.2 then 1 else -1

private theorem sideMove {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) (i : Fin n) :
    side (move σ e) (σ i) = signE σ e * side e i := by
  unfold move mkE signE
  split <;> simp [side,Equiv.apply_eq_iff_eq] <;> ring

private def both {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Equiv.Perm (Rect n) :=
  (edgeEquiv σ).prodCongr (edgeEquiv τ)

private def sg {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (r : Rect n) := signE σ r.1 * signE τ r.2

private theorem vecMove {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (r : Rect n) (p : Fin n × Fin n) :
    vec (both σ τ r) (σ p.1,τ p.2) = sg σ τ r * vec r p := by
  change side (move σ r.1) (σ p.1) * side (move τ r.2) (τ p.2) = _
  rw [sideMove,sideMove]; unfold sg vec; ring

private theorem signSq {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (r : Rect n) : sg σ τ r * sg σ τ r = 1 := by
  unfold sg signE; split <;> split <;> norm_num

private theorem signAbs {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (r : Rect n) : |sg σ τ r|=1 := by
  unfold sg signE; split <;> split <;> norm_num

private theorem transEdge {n : ℕ} (a b : Edge n) :
    ∃ σ : Equiv.Perm (Fin n), move σ a=b := by
  let u := Equiv.swap a.val.1 b.val.1
  let v := Equiv.swap (u a.val.2) b.val.2
  have ha : u a.val.1 = b.val.1 := Equiv.swap_apply_left ..
  have ne : b.val.1 ≠ u a.val.2 := ha ▸ u.injective.ne a.property.ne
  have first : v (u a.val.1) = b.val.1 := by
    rw [ha]; exact Equiv.swap_apply_of_ne_of_ne ne b.property.ne
  have second : v (u a.val.2) = b.val.2 := Equiv.swap_apply_left ..
  refine ⟨u.trans v,?_⟩
  apply Subtype.ext
  simp [move,mkE,first,second,b.property]

private theorem transport {n : ℕ} (σ τ : Equiv.Perm (Fin n)) {s : Finset (Rect n)} {r : Rect n}
    (h : Small s r) : Small (s.map (both σ τ).toEmbedding) (both σ τ r) := by
  classical
  obtain ⟨u,c,sub,bd,eq⟩ := h
  let e := both σ τ
  let f := sg σ τ
  refine ⟨u.map e.toEmbedding,fun q => f r * (f (e.symm q) * c (e.symm q)),map_subset_map.mpr sub,?_,?_⟩
  · intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hq
    simpa [f,abs_mul,signAbs] using bd j hj
  · funext p
    obtain ⟨i,hi⟩ := σ.surjective p.1
    obtain ⟨j,hj⟩ := τ.surjective p.2
    have heq : p=(σ i,τ j) := Prod.ext hi.symm hj.symm
    rw [heq,Finset.sum_apply,Finset.sum_map]
    simp only [Equiv.coe_toEmbedding,Equiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul,e]
    simp only [fun a => vecMove σ τ a (i,j)]
    have hh := congrFun eq (i,j)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    change ∑ a∈u, (f r * (f a * c a)) * (f a * vec a (i,j)) = f r * vec r (i,j)
    rw [← hh,Finset.mul_sum]; apply sum_congr rfl; intro a _
    calc
      _ = f r * ((f a * f a) * (c a * vec a (i,j))) := by ring
      _ = _ := by rw [show f a * f a=1 from signSq ..,one_mul]

private theorem failSym {n m : ℕ} (a b : Rect n) : (fails m a).card=(fails m b).card := by
  classical
  suffices ∀ a b : Rect n, (fails m a).card ≤ (fails m b).card by exact le_antisymm (this a b) (this b a)
  intro a b
  obtain ⟨σ,hσ⟩ := transEdge b.1 a.1
  obtain ⟨τ,hτ⟩ := transEdge b.2 a.2
  let e := both σ τ
  have hab : e b=a := Prod.ext hσ hτ
  apply card_le_card_of_injOn (fun s => s.map e.symm.toEmbedding)
  · intro s hs
    obtain ⟨hs,no⟩ := mem_filter.mp hs
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by simpa using (mem_powersetCard.mp hs).2⟩,?_⟩
    intro small
    have z := transport σ τ small
    rw [←hab] at no
    apply no
    change Small ((s.map e.symm.toEmbedding).map e.toEmbedding) (e b) at z
    have eq : (s.map e.symm.toEmbedding).map e.toEmbedding = s := by ext x; simp
    rwa [eq] at z
  · intro x _ y _ h
    exact Finset.map_injective _ h

private theorem upper {n : ℕ} (m : ℕ) (r : Rect n) :
    (m+1)*(fails m r).card ≤ n^2*(Fintype.card (Rect n)).choose m := by
  classical
  let N := Fintype.card (Rect n)
  let U := (univ : Finset (Rect n)).powersetCard (m+1)
  let A := (univ : Finset (Rect n)).sigma (fails m)
  let D := U.sigma bad
  let join : (Σ _ : Rect n, Finset (Rect n)) → (Σ _ : Finset (Rect n), Rect n) :=
    fun p => ⟨insert p.1 p.2,p.1⟩
  have parts {a : Rect n} {s : Finset (Rect n)} (hs : s∈fails m a) :
      s.card=m ∧ a∉s ∧ ¬Small s a := by
    obtain ⟨h,no⟩ := mem_filter.mp hs
    exact ⟨(mem_powersetCard.mp h).2,fun h => no (small_mem h),no⟩
  have le : A.card ≤ D.card := by
    apply card_le_card_of_injOn join
    · rintro ⟨a,s⟩ hs
      obtain ⟨size,absent,no⟩ := parts (mem_sigma.mp hs).2
      apply mem_sigma.mpr
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_filter.mpr ⟨mem_insert_self ..,?_⟩⟩
      · simpa [join,absent,size]
      · simpa [join,absent] using no
    · rintro ⟨a,s⟩ hs ⟨b,t⟩ ht eq
      have key := congrArg Sigma.fst eq
      have h : a=b := congrArg (fun p : Σ _ : Finset (Rect n), Rect n => p.2) eq
      subst b
      obtain ⟨_,as',_⟩ := parts (mem_sigma.mp hs).2
      obtain ⟨_,at',_⟩ := parts (mem_sigma.mp ht).2
      change insert a s=insert a t at key
      have := congrArg (fun u : Finset (Rect n) => u.erase a) key
      have st : s=t := by simpa [as',at'] using this
      cases st; rfl
  have ca : A.card=N*(fails m r).card := by
    rw [show A.card=∑ a, (fails m a).card from Finset.card_sigma ..]
    simp only [fun a => failSym (m:=m) a r]; simp [N]
  have cd : D.card ≤ N.choose (m+1)*n^2 := by
    calc
      D.card = ∑ s∈U, (bad s).card := Finset.card_sigma ..
      _ ≤ ∑ _s∈U, n^2 := sum_le_sum fun s _ => badBound s
      _ = _ := by simp [U,N,card_powersetCard]
  have base := (ca ▸ le).trans cd
  have h : N*((m+1)*(fails m r).card) ≤ N*(n^2*N.choose m) := calc
    _ = (N*(fails m r).card)*(m+1) := by ring
    _ ≤ (N.choose (m+1)*n^2)*(m+1) := Nat.mul_le_mul_right _ base
    _ = (N.choose (m+1)*(m+1))*n^2 := by ring
    _ = (N.choose m*(N-m))*n^2 := by rw [Nat.choose_succ_right_eq]
    _ ≤ (N.choose m*N)*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    _ = _ := by ring
  letI : Nonempty (Rect n) := ⟨r⟩
  exact Nat.le_of_mul_le_mul_left h Fintype.card_pos

private theorem lower {n : ℕ} (m : ℕ) (r : Rect n) : (avoids r).card.choose m ≤ (fails m r).card := by
  classical
  rw [←card_powersetCard]
  apply card_le_card
  intro s hs
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hs
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
  rintro ⟨u,c,ss,_,eq⟩
  have z := congrFun eq (r.1.val.1,r.2.val.1)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at z
  have vanish (q) (hq : q∈u) : vec q (r.1.val.1,r.2.val.1)=0 := by
    rcases (mem_filter.mp (sub (ss hq))).2 with ⟨a,b⟩|⟨a,b⟩
    · simp [vec,side,a.symm,b.symm]
    · simp [vec,side,a.symm,b.symm]
  rw [sum_eq_zero fun q hq => by rw [vanish q hq,mul_zero]] at z
  simp [vec,side,r.1.property.ne,r.2.property.ne] at z

end OMA.RectProb

theorem OMA.solution : type_of% @OMA.S_mo_83276.main := by
  intro n m r
  exact ⟨OMA.RectProb.lower m r,OMA.RectProb.upper m r⟩
