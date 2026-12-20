import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! A uniform ordinary-graph bound from oriented books and a bipartite cut. -/

open Finset SimpleGraph
open scoped Classical

open UpperTurns

open scoped Classical

namespace BookOrientation

theorem orient_books {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) {t : ℕ} (ht : 4≤t)
    (light : ∀ u v, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card < t) :
    ∃ B : V → V → Prop,
      (∀ u v, B u v → G.Adj u v) ∧
      (∀ u v, G.Adj u v → (B u v ↔ ¬B v u)) ∧
      (∀ u v z, G.Adj u v → G.Adj z v → z≠u →
        t ≤ (G.neighborFinset u ∩ G.neighborFinset z).card → B u v) := by
  classical
  let M := fun u v => ∃ z, z≠u ∧ G.Adj z v ∧ t≤(G.neighborFinset u ∩ G.neighborFinset z).card
  have excl {u v : V} (uv : G.Adj u v) (p : M u v) (q : M v u) : False := by
    obtain ⟨z,zu,zv,zuW⟩ := p
    obtain ⟨w,wv,wu,wvW⟩ := q
    have nz : ¬G.Adj u z := fun h => (light u z h).not_ge zuW
    have zw : z≠w := fun e => nz (e ▸ wu.symm)
    let P := G.neighborFinset u ∩ G.neighborFinset z
    let Q := G.neighborFinset v ∩ G.neighborFinset w
    have grab (S A : Finset V) (sa : S.card ≤ 3) (a : t ≤ A.card) :
        ∃ x ∈ A, x ∉ S := exists_mem_notMem_of_card_lt_card (by omega)
    obtain ⟨x,hx,xx⟩ := grab {v,w} P (by
      have h := card_insert_le v {w}
      simp only [card_singleton] at h
      omega) zuW
    obtain ⟨y,hy,yy⟩ := grab {u,z,x} Q (by
      have h := card_insert_le u {z,x}
      have h' := card_insert_le z {x}
      simp only [card_singleton] at h'
      omega) wvW
    obtain ⟨ux,zx⟩ : G.Adj u x ∧ G.Adj z x := by simpa only [P,mem_inter,mem_neighborFinset] using hx
    obtain ⟨vy,wy⟩ : G.Adj v y ∧ G.Adj w y := by simpa only [Q,mem_inter,mem_neighborFinset] using hy
    simp only [mem_insert,mem_singleton,not_or] at xx yy
    apply no_six hf (x:=v) (a:=z) (b:=x) (y:=u) (c:=w) (d:=y) _ zv.symm zx ux.symm wu.symm wy vy.symm
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true,not_false_eq_true]
    exact ⟨⟨zv.ne.symm,Ne.symm xx.1,uv.ne.symm,Ne.symm wv,vy.ne⟩,
      ⟨zx.ne,zu,zw,Ne.symm yy.2.1⟩,
      ⟨ux.ne.symm,xx.2,Ne.symm yy.2.2⟩,⟨wu.ne.symm,Ne.symm yy.1⟩,wy.ne⟩
  let B := fun u v => G.Adj u v ∧ (M u v ∨ (¬M v u ∧ u<v))
  refine ⟨B,fun _ _ h => h.1,?_,fun u v z h hz zn w => ⟨h,Or.inl ⟨z,zn,hz,w⟩⟩⟩
  intro u v h
  change (G.Adj u v ∧ _) ↔ ¬(G.Adj v u ∧ _)
  by_cases p : M u v
  · have q : ¬M v u := fun r => excl h p r
    simp [h,h.symm,p,q]
  by_cases q : M v u
  · simp [h,h.symm,p,q]
  simp [h,h.symm,p,q,lt_iff_le_and_ne,h.ne,h.ne.symm]

theorem compatible {V : Type*} {G : SimpleGraph V} (hf : (cycleGraph 6).Free G)
    {x a b y c d : V} (xa : G.Adj x a) (ab : G.Adj a b) (by' : G.Adj b y)
    (xc : G.Adj x c) (cd : G.Adj c d) (dy : G.Adj d y)
    (xb : x≠b) (xd : x≠d) (ya : y≠a) (yc : y≠c)
    (xb' : ¬G.Adj x b) (xd' : ¬G.Adj x d) (ya' : ¬G.Adj y a) :
    a=c ∨ b=d := by
  by_contra! neq
  apply no_six hf (x:=x) (a:=a) (b:=b) (y:=y) (c:=d) (d:=c) _ xa ab by' dy.symm cd.symm xc.symm
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨xa.ne,xb,fun h => ya' (h ▸ xa),xd,xc.ne⟩,
    ⟨ab.ne,ya.symm,fun h => xd' (h ▸ xa),neq.1⟩,
    ⟨by'.ne,neq.2,fun h => xb' (h.symm ▸ xc)⟩,
    ⟨dy.ne.symm,yc⟩,cd.ne.symm⟩

theorem star_cover {V : Type*} (P : V → V → Prop)
    (h : ∀ {u v a b}, P u v → P a b → u=a ∨ v=b) :
    (∀ u v, ¬P u v) ∨ (∃ u, ∀ a b, P a b → a=u) ∨ (∃ v, ∀ a b, P a b → b=v) := by
  classical
  by_cases empty : ∀ u v, ¬P u v
  · exact Or.inl empty
  push_neg at empty
  obtain ⟨u,v,uv⟩ := empty
  by_cases fixed : ∀ a b, P a b → a=u
  · exact Or.inr (Or.inl ⟨u,fixed⟩)
  push_neg at fixed
  obtain ⟨a,b,ab,au⟩ := fixed
  obtain rfl := (h ab uv).resolve_left au
  refine Or.inr (Or.inr ⟨b,?_⟩)
  intro c d cd
  by_contra db
  exact au ((h cd ab).resolve_right db |>.symm.trans ((h cd uv).resolve_right db))

theorem turn_weights {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ W : V → V → V → ℕ,
      (∀ v u x, 0<W v u x → G.Adj v u ∧ G.Adj u x ∧ x≠v ∧ ¬G.Adj v x) ∧
      (∀ v u x, W v u x ≤ 2) ∧
      (∀ v x, ∑ u, W v u x ≤ 2) ∧
      (∀ v u x, G.Adj v u → G.Adj u x → x≠v → ¬G.Adj v x →
        W v u x = if (G.neighborFinset v ∩ G.neighborFinset x).card=1 then 2
          else if (G.neighborFinset v ∩ G.neighborFinset x).card=2 then 1 else 0) := by
  classical
  let N := fun v x => G.neighborFinset v ∩ G.neighborFinset x
  let g := fun v x => if (N v x).card=1 then 2 else if (N v x).card=2 then 1 else 0
  let W := fun v u x => if u∈N v x ∧ x≠v ∧ ¬G.Adj v x then g v x else 0
  refine ⟨W,?_,?_,?_,?_⟩
  · intro v u x h
    have ok : u∈N v x ∧ x≠v ∧ ¬G.Adj v x := by
      by_contra bad
      simp [W,bad] at h
    obtain ⟨vu,xu⟩ : G.Adj v u ∧ G.Adj x u := by simpa only [N,mem_inter,mem_neighborFinset] using ok.1
    exact ⟨vu,xu.symm,ok.2⟩
  · intro v u x
    simp only [W,g]
    split_ifs <;> decide
  · intro v x
    by_cases h : x≠v ∧ ¬G.Adj v x
    · simp only [W,h.1,h.2,not_false_eq_true,and_true,←sum_filter,filter_mem_eq_inter,univ_inter,
        sum_const,nsmul_eq_mul]
      dsimp only [g]
      split_ifs with a b
      · simp [h.1,a]
      · simp [h.1,b]
      · simp
    · have hh : ∀ u, ¬(u∈N v x ∧ x≠v ∧ ¬G.Adj v x) := fun _ k => h k.2
      simp [W,hh]
  · intro v u x vu ux xv nx
    have hu : u∈N v x := by simp [N,vu,ux.symm]
    rw [show W v u x = g v x from if_pos ⟨hu,xv,nx⟩]

theorem turn_cell {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) (W : V → V → V → ℕ)
    (safe : ∀ v u x, 0<W v u x → G.Adj v u ∧ G.Adj u x ∧ x≠v ∧ ¬G.Adj v x)
    (small : ∀ v u x, W v u x ≤ 2) (budget : ∀ v x, ∑ u, W v u x ≤ 2) (x y : V) :
    ∑ a, ∑ b, W b a x * W a b y ≤ 4 := by
  classical
  let P := fun a b => 0<W b a x ∧ 0<W a b y
  have h {a b c d : V} (p : P a b) (q : P c d) : a=c ∨ b=d := by
    obtain ⟨ba,ax,xb,bx⟩ := safe _ _ _ p.1
    obtain ⟨_,by',ya,ay⟩ := safe _ _ _ p.2
    obtain ⟨dc,cx,xd,dx⟩ := safe _ _ _ q.1
    obtain ⟨_,dy,yc,_⟩ := safe _ _ _ q.2
    exact compatible hf ax.symm ba.symm by' cx.symm dc.symm dy xb xd ya yc
      (fun k => bx k.symm) (fun k => dx k.symm) (fun k => ay k.symm)
  have zero {a b : V} (p : ¬P a b) : W b a x * W a b y = 0 := by
    by_contra ne
    exact p ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul ne),Nat.pos_of_ne_zero (right_ne_zero_of_mul ne)⟩
  rcases star_cover P h with e | ⟨u,hu⟩ | ⟨v,hv⟩
  · simp [fun a b => zero (e a b)]
  · rw [sum_eq_single u]
    · exact (sum_le_sum (fun b _ => Nat.mul_le_mul_right _ (small b u x))).trans
        (by rw [←mul_sum]; have := budget u y; omega)
    · intro a _ au
      exact sum_eq_zero (fun b _ => zero (fun p => au (hu _ _ p)))
    · simp
  · rw [sum_comm,sum_eq_single v]
    · exact (sum_le_sum (fun a _ => Nat.mul_le_mul_left _ (small a v y))).trans
        (by rw [←sum_mul]; have := budget v x; omega)
    · intro b _ bv
      exact sum_eq_zero (fun a _ => zero (fun p => bv (hv _ _ p)))
    · simp

theorem charged_quota {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) {t : ℕ} (ht : 4≤t)
    (light : ∀ u v, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card < t)
    (B : V → V → Prop) [DecidableRel B]
    (mark : ∀ u v z, G.Adj u v → G.Adj z v → z≠u →
      t ≤ (G.neighborFinset u ∩ G.neighborFinset z).card → B u v)
    (W : V → V → V → ℕ)
    (rule : ∀ v u x, G.Adj v u → G.Adj u x → x≠v → ¬G.Adj v x →
        W v u x = if (G.neighborFinset v ∩ G.neighborFinset x).card=1 then 2
          else if (G.neighborFinset v ∩ G.neighborFinset x).card=2 then 1 else 0)
    {u v : V} (vu : G.Adj v u) :
    ∃ F : Finset V, F.card ≤ 2*t ∧ ∀ x ∈ G.neighborFinset u, x∉F →
      2 ≤ W v u x + (if B u v ∧ B u x then 1 else 0) := by
  classical
  let A := (G.neighborFinset u).filter (fun x => x≠v ∧ ¬G.Adj v x ∧
    ∃ z, z≠u ∧ G.Adj v z ∧ G.Adj z x)
  let F₀ := insert v (G.neighborFinset u ∩ G.neighborFinset v)
  have fs : F₀.card ≤ t := by
    have h := card_insert_le v (G.neighborFinset u ∩ G.neighborFinset v)
    have l := light u v vu.symm
    dsimp only [F₀]
    omega
  have other {x : V} (ux : x∈G.neighborFinset u) (xF : x∉F₀) : x≠v ∧ ¬G.Adj v x := by
    simp only [F₀,mem_insert,mem_inter,ux,true_and,mem_neighborFinset,not_or] at xF
    exact xF
  have unique {x : V} (ux : x∈G.neighborFinset u) (xF : x∉F₀) (xA : x∉A) :
      W v u x=2 := by
    obtain ⟨xv,nx⟩ := other ux xF
    have ax : G.Adj u x := by simpa only [mem_neighborFinset] using ux
    have same : (G.neighborFinset v ∩ G.neighborFinset x) = {u} := by
      ext z
      simp only [mem_inter,mem_neighborFinset,mem_singleton]
      constructor
      · rintro ⟨vz,xz⟩
        by_contra zu
        exact xA (mem_filter.mpr ⟨ux,xv,nx,z,zu,vz,xz.symm⟩)
      · rintro rfl
        exact ⟨vu,ax.symm⟩
    simp [rule v u x vu ax xv nx,same]
  by_cases thin : A.card<t
  · refine ⟨F₀∪A,(card_union_le F₀ A).trans (by omega),?_⟩
    intro x ux xF
    simp only [mem_union,not_or] at xF
    rw [unique ux xF.1 xF.2]
    omega
  obtain ⟨w,hw,w',hw',ww⟩ := one_lt_card.mp (show 1<A.card by omega)
  have props {x : V} (h : x∈A) : G.Adj u x ∧ x≠v ∧ ¬G.Adj v x ∧
      ∃ z, z≠u ∧ G.Adj v z ∧ G.Adj z x := by
    simpa only [A,mem_filter,mem_neighborFinset] using h
  obtain ⟨uw,wv,nw,z,zu,vz,zw⟩ := props hw
  obtain ⟨uw',wv',nw',z',zu',vz',zw'⟩ := props hw'
  obtain rfl := (fork hf vu uw uw' vz vz' zw zw' wv wv' zu zu' nw nw').resolve_left ww
  have all {x z' : V} (h : x∈A) (nz : z'≠u) (vz' : G.Adj v z') (zx : G.Adj z' x) : z'=z := by
    obtain ⟨ux,xv,nx,_⟩ := props h
    by_cases xw : x=w
    · subst x
      exact (fork hf vu uw uw' vz' vz zx zw' wv wv' nz zu nw nw').resolve_left ww
    exact (fork hf vu ux uw vz' vz zx zw xv wv nz zu nx nw).resolve_left xw
  have adj {x : V} (h : x∈A) : G.Adj z x := by
    obtain ⟨_,_,_,j,ju,vj,jx⟩ := props h
    simpa only [all h ju vj jx] using jx
  have ach : A ⊆ G.neighborFinset u ∩ G.neighborFinset z := by
    intro x h
    simp [(props h).1,adj h]
  have wide := (le_of_not_gt thin).trans (card_le_card ach)
  have bv := mark u v z vu.symm vz.symm zu wide
  refine ⟨F₀,by omega,?_⟩
  intro x ux xF
  by_cases xa : x∈A
  · obtain ⟨ux',xv,nx,_⟩ := props xa
    have pair : G.neighborFinset v ∩ G.neighborFinset x = {z,u} := by
      ext j
      simp only [mem_inter,mem_neighborFinset,mem_insert,mem_singleton]
      constructor
      · rintro ⟨vj,xj⟩
        by_cases ju : j=u
        · exact Or.inr ju
        exact Or.inl (all xa ju vj xj.symm)
      · rintro (rfl|rfl)
        · exact ⟨vz,(adj xa).symm⟩
        · exact ⟨vu,ux'.symm⟩
    have bx := mark u x z ux' (adj xa) zu wide
    simp [rule v u x vu ux' xv nx,pair,zu,bv,bx]
  · rw [unique ux xF xa]
    omega

theorem summed_capacity {n : ℕ} {G : SimpleGraph (Fin n)}
    (hf : (cycleGraph 6).Free G) (W : Fin n → Fin n → Fin n → ℕ)
    (safe : ∀ v u x, 0<W v u x → G.Adj v u ∧ G.Adj u x ∧ x≠v ∧ ¬G.Adj v x)
    (small : ∀ v u x, W v u x ≤ 2) (budget : ∀ v x, ∑ u, W v u x ≤ 2) :
    ∑ d : G.Dart, ((∑ x, W d.snd d.fst x : ℕ):ℝ)*((∑ y, W d.fst d.snd y):ℕ) ≤ 4*(n:ℝ)^2 := by
  classical
  let Z := fun v u => ∑ x, W v u x
  have a (x : Fin n) := sum_le_sum (s:=univ) (fun y _ => turn_cell hf W safe small budget x y)
  have total := sum_le_sum (s:=univ) (fun x _ => a x)
  have eq : (∑ u, ∑ v, Z v u * Z u v) = ∑ x, ∑ y, ∑ u, ∑ v, W v u x * W u v y := by
    have expand (u v : Fin n) : Z v u * Z u v = ∑ x, ∑ y, W v u x * W u v y := by
      dsimp only [Z]
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
    simp only [expand]
    conv_lhs =>
      enter [2,u]
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    conv_lhs =>
      enter [2,u]
      rw [sum_comm]
    rw [sum_comm]
  have ne : ∑ u, ∑ v, Z v u*Z u v ≤ 4*n^2 := by
    rw [eq]
    exact total.trans_eq (by simp [sum_const,nsmul_eq_mul,pow_two,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc])
  rw [sum_darts_by_neighbors G (fun u v => (Z v u:ℝ)*Z u v)]
  have row (u : Fin n) : ∑ v ∈ G.neighborFinset u, (Z v u:ℝ)*Z u v ≤
      ∑ v, (Z v u:ℝ)*Z u v := by
    exact sum_le_univ_sum_of_nonneg (fun _ => by positivity)
  exact (sum_le_sum (fun u _ => row u)).trans (by exact_mod_cast ne)

theorem summed_quota {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (B : V → V → Prop) [DecidableRel B] (W : V → V → V → ℕ) {t : ℕ} {v u : V}
    (quota : ∃ F : Finset V, F.card ≤ 2*t ∧ ∀ x ∈ G.neighborFinset u, x∉F →
      2 ≤ W v u x + (if B u v ∧ B u x then 1 else 0)) :
    2*G.degree u ≤ (∑ x, W v u x) + (if B u v then ((G.neighborFinset u).filter (B u)).card else 0) + 4*t := by
  classical
  obtain ⟨F,fs,qrow⟩ := quota
  let N := G.neighborFinset u
  have point (x : V) (hx : x∈N) : 2 ≤ W v u x + (if B u v ∧ B u x then 1 else 0) +
      (if x∈F then 2 else 0) := by
    by_cases xf : x∈F
    · simp [xf]
    · simpa [xf] using qrow x hx xf
  have total := sum_le_sum (s:=N) point
  have core : (∑ x ∈ N, W v u x) ≤ ∑ x, W v u x :=
    sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have error : (∑ x ∈ N, if x∈F then 2 else 0) ≤ 4*t := by
    simp only [←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,Nat.cast_id]
    have h := card_le_card (inter_subset_right (s₁:=N) (s₂:=F))
    omega
  have debit : (∑ x ∈ N, if B u v ∧ B u x then 1 else 0) =
      if B u v then (N.filter (B u)).card else 0 := by
    by_cases b : B u v <;> simp [b,←sum_filter]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at total
  rw [debit] at total
  change 2*G.degree u ≤ _ + (if B u v then (N.filter (B u)).card else 0) + _
  have dn : N.card=G.degree u := G.card_neighborFinset_eq_degree u
  omega

theorem chord_rate {s : ℝ} (hp : 0≤ s) (hs : s≤1) :
    let H : ℝ := 90856/100000
    let L : ℝ := 7937/10000
    let a := H-(H-L)*max 0 (2*s-1)
    L≤a ∧ a≤1 ∧ a^3≤1-s/2 := by
  dsimp only
  rcases le_total (2*s-1) 0 with h|h
  · rw [max_eq_left h]
    norm_num
    linarith
  rw [max_eq_right h]
  let k := 2*s-1
  have hk : 0≤k := h
  have ku : k≤1 := by dsimp only [k]; linarith
  let H : ℝ := 90856/100000
  let L : ℝ := 7937/10000
  change L≤H-(H-L)*k ∧ H-(H-L)*k≤1 ∧ (H-(H-L)*k)^3≤1-s/2
  have p : 0 ≤ k*(1-k)*(H-L)^2*((2-k)*H+(1+k)*L) := by
    have hu : 0≤2-k := by linarith
    have hl : 0≤1+k := by linarith
    dsimp only [H,L]; positivity
  have e : (H-(H-L)*k)^3 ≤ (1-k)*H^3+k*L^3 := by linarith only [p]
  dsimp only [H,L,k] at e ⊢
  constructor
  · linarith
  constructor
  · linarith
  nlinarith only [e,mul_nonneg (show 0≤1-(2*s-1) by linarith) (by norm_num :
    0≤(3/4:ℝ)-(90856/100000:ℝ)^3),mul_nonneg h (by norm_num : 0≤(1/2:ℝ)-(7937/10000:ℝ)^3)]

theorem cube_loss {a z k h : ℝ} (al : (7937/10000:ℝ)≤a) (ak : a^3≤k)
    (hz : 0≤z) (hk : k-h≤z) (hh : 0≤h) :
    (max 0 (a-2*h))^3 ≤ z := by
  rcases le_total (a-2*h) 0 with e|e
  · simpa [max_eq_left e] using hz
  rw [max_eq_right e]
  let r := a-2*h
  have rp : 0≤r := e
  have ap : 0≤a := by linarith
  have sq : (1/2:ℝ)≤a^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr al) (show 0≤a+7937/10000 by linarith)]
  have aux : 0≤2*h*(a^2+a*r+r^2-1/2) := by
    have mul := mul_nonneg ap rp
    have j : 0≤a^2+a*r+r^2-1/2 := by nlinarith only [sq,mul,sq_nonneg r]
    positivity
  dsimp only [r] at aux
  linarith only [ak,hk,aux]

theorem tail_weights {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Fin n → Fin n → Prop) [DecidableRel B] (f : Fin n → ℝ) :
    (∑ d : G.Dart, if B d.fst d.snd then f d.fst else 0) =
      ∑ v, (((G.neighborFinset v).filter (B v)).card:ℝ)*f v := by
  classical
  rw [sum_darts_by_neighbors G (fun u v => if B u v then f u else 0)]
  apply sum_congr rfl
  intro u _
  simp only [←sum_filter,sum_const,nsmul_eq_mul]

theorem flip_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (k : V → V → ℝ) :
    (∑ d : G.Dart, k d.fst d.snd) = ∑ d : G.Dart, k d.snd d.fst :=
  Equiv.sum_comp ((Dart.symm_involutive (G:=G)).toPerm _) (fun d : G.Dart => k d.snd d.fst)

theorem oriented_mass {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Fin n → Fin n → Prop) [DecidableRel B]
    (orient : ∀ u v, G.Adj u v → (B u v ↔ ¬B v u)) :
    (∑ v, (((G.neighborFinset v).filter (B v)).card:ℝ)) = G.edgeFinset.card := by
  classical
  let k := fun u v => if B u v then (1:ℝ) else 0
  have one (d : G.Dart) : k d.fst d.snd+k d.snd d.fst=1 := by
    dsimp only [k]; have h := orient _ _ d.adj
    split_ifs <;> norm_num <;> tauto
  have h := sum_congr (s₁:=univ) rfl (fun d _ => one d)
  rw [sum_add_distrib,←flip_sum G k] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,G.dart_card_eq_twice_card_edges,
    Nat.cast_mul,Nat.cast_ofNat] at h
  have b := tail_weights G B (fun _ => (1:ℝ))
  simp only [mul_one] at b
  change (∑ d : G.Dart, k d.fst d.snd) = _ at b
  linarith only [h,b]

theorem oriented_bound {n : ℕ} {G : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free G)
    {t : ℕ} (ht : 4≤t) (light : ∀ u v, G.Adj u v →
      (G.neighborFinset u ∩ G.neighborFinset v).card < t)
    (B : Fin n → Fin n → Prop) [DecidableRel B]
    (orient : ∀ u v, G.Adj u v → (B u v ↔ ¬B v u))
    (mark : ∀ u v z, G.Adj u v → G.Adj z v → z≠u →
      t ≤ (G.neighborFinset u ∩ G.neighborFinset z).card → B u v) :
    let H : ℝ := 90856/100000
    let L : ℝ := 7937/10000
    let o (v : Fin n) := (((G.neighborFinset v).filter (B v)).card:ℝ)
    2*H*G.edgeFinset.card ≤ (n:ℝ)^(4/3:ℝ) + 2*(H-L)*(∑ v, max 0 (2*o v-G.degree v)) + 8*t*n := by
  classical
  dsimp only
  let H : ℝ := 90856/100000
  let L : ℝ := 7937/10000
  let o := fun v => (((G.neighborFinset v).filter (B v)).card:ℝ)
  let d := fun v => (G.degree v:ℝ)
  let s := fun v => o v / d v
  let P := fun v => max 0 (2*o v-d v)
  let f := fun v => H-(H-L)*max 0 (2*s v-1)
  let a := fun u v => if B u v then f u else 1
  let k := fun u v => if B u v then 1-s u/2 else 1
  let er := fun u => (4*t:ℝ)/d u
  let r := fun u v => max 0 (a u v - er u)
  have op (u) : 0≤o u := Nat.cast_nonneg _
  have dp (u) : 0≤d u := Nat.cast_nonneg _
  have od (u) : o u≤d u := by
    dsimp only [o,d]
    exact_mod_cast (show ((G.neighborFinset u).filter (B u)).card ≤ G.degree u by
      simpa only [card_neighborFinset_eq_degree] using card_le_card (filter_subset (B u) (G.neighborFinset u)))
  have sp (u) : 0≤ s u := div_nonneg (op u) (dp u)
  have su (u) : s u≤1 := div_le_one_of_le₀ (od u) (dp u)
  have rate (u) : L≤f u ∧ f u≤1 ∧ (f u)^3≤1-s u/2 := chord_rate (sp u) (su u)
  have ac (u v) : L≤a u v ∧ a u v≤1 ∧ (a u v)^3≤k u v := by
    dsimp only [a,k]
    split_ifs
    · exact rate u
    · norm_num [L]
  have ep (u) : 0 ≤ er u := div_nonneg (by positivity) (dp u)
  have rp (u v) : 0≤r u v := le_max_left _ _
  have au (u v) : 0≤a u v := (by norm_num [L] : 0≤L).trans (ac u v).1
  have ru (u v) : r u v≤1 := max_le (by norm_num) (by have := (ac u v).2.1; have := ep u; linarith)
  obtain ⟨W,safe,small,budget,rule⟩ := turn_weights G
  let Z := fun u v => ((∑ x, W v u x : ℕ):ℝ)
  have zp (u v) : 0≤Z u v := Nat.cast_nonneg _
  have deg {u v : Fin n} (uv : G.Adj u v) : 0<d u := by
    dsimp only [d]
    exact_mod_cast (G.degree_pos_iff_exists_adj u).mpr ⟨v,uv⟩
  have row {u v : Fin n} (uv : G.Adj u v) : 2*(d u*(r u v)^3) ≤ Z u v := by
    have raw := summed_quota G B W (charged_quota hf ht light B mark W rule uv.symm)
    have pos := deg uv
    have q : 2*d u ≤ Z u v + (if B u v then o u else 0) + 4*t := by
      dsimp only [Z,o,d]
      split_ifs with bv
      · simp only [bv,if_true] at raw
        exact_mod_cast raw
      · simp only [bv,if_false] at raw
        exact_mod_cast raw
    have lower : k u v-(2*t:ℝ)/d u ≤ Z u v/(2*d u) := by
      dsimp only [k,s]
      split_ifs at q ⊢ with bv
      all_goals field_simp [pos.ne'] <;> linarith only [q]
    have hh := cube_loss (ac u v).1 (ac u v).2.2 (div_nonneg (zp u v) (by positivity : 0≤2*d u)) lower
      (div_nonneg (by positivity) pos.le)
    have iden : 2*((2*t:ℝ)/d u)=er u := by dsimp only [er]; ring
    rw [iden] at hh
    change r u v ^3 ≤ _ at hh
    have hh' := (le_div_iff₀ (by positivity : 0<2*d u)).1 hh
    linarith only [hh']
  have total := summed_capacity hf W safe small budget
  change (∑ e : G.Dart, Z e.fst e.snd * Z e.snd e.fst) ≤ _ at total
  have cost (e : G.Dart) :
      4*((d e.fst*(r e.fst e.snd)^3)*(d e.snd*(r e.snd e.fst)^3)) ≤
      Z e.fst e.snd * Z e.snd e.fst := by
    have h := mul_le_mul (row e.adj) (row e.adj.symm)
      (by positivity : 0≤2*(d e.snd*(r e.snd e.fst)^3)) (zp _ _)
    linarith only [h]
  have sm := (sum_le_sum (s:=univ) (fun e _ => cost e)).trans total
  rw [←mul_sum] at sm
  have limit := weighted_nonneg (H:=G) (fun e => r e.fst e.snd) (fun e => rp e.fst e.snd)
    (s:=1) (by norm_num) (by
      simp only [one_pow,mul_one]
      change (∑ e : G.Dart, (d e.fst*(r e.fst e.snd)^3)*(d e.snd*(r e.snd e.fst)^3)) ≤ _
      linarith only [sm])
  simp only [one_mul] at limit
  change (∑ e : G.Dart, r e.fst e.snd * r e.snd e.fst) ≤ (n:ℝ)^(4/3:ℝ) at limit
  have lower (u v) : a u v*a v u ≤ r u v*r v u + er u + er v := by
    have l : a u v-r u v ≤ er u := by have := le_max_right 0 (a u v-er u); change _ ≤ r u v at this; linarith
    have m : a v u-r v u ≤ er v := by have := le_max_right 0 (a v u-er v); change _ ≤ r v u at this; linarith
    have h1 := mul_le_mul_of_nonneg_right l (au v u)
    have h2 := mul_le_mul_of_nonneg_left m (rp u v)
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_left (ac v u).2.1 (ep u),
      mul_le_mul_of_nonneg_right (ru u v) (ep v)]
  have dart_bound (e : G.Dart) :
      (if B e.fst e.snd then f e.fst else 0)+(if B e.snd e.fst then f e.snd else 0) ≤
      r e.fst e.snd*r e.snd e.fst+er e.fst+er e.snd := by
    have h := lower e.fst e.snd
    have xor := orient _ _ e.adj
    dsimp only [a] at h
    by_cases b : B e.fst e.snd
    · simpa only [b,xor.mp b,if_true,if_false,add_zero,mul_one] using h
    · have bb : B e.snd e.fst := by tauto
      simpa only [b,bb,if_true,if_false,zero_add,one_mul] using h
  have mass := sum_le_sum (s:=univ) (fun e _ => dart_bound e)
  simp only [sum_add_distrib] at mass
  rw [←flip_sum G (fun u v => if B u v then f u else 0),←flip_sum G (fun u _ => er u)] at mass
  rw [tail_weights G B f] at mass
  have inv := UpperDegree.inverse_sum G
  rw [Fintype.card_fin] at inv
  have err : (∑ e : G.Dart, er e.fst) ≤ 4*t*n := by
    dsimp only [er,d]
    simp only [div_eq_mul_inv,←mul_sum] at inv ⊢
    simp only [one_mul] at inv
    exact mul_le_mul_of_nonneg_left inv (by positivity)
  have cg : 0≤H-L := by norm_num [H,L]
  have vertex (u) : H*o u - (H-L)*P u ≤ o u*f u := by
    by_cases zero : d u=0
    · have oz := le_antisymm ((od u).trans_eq zero) (op u)
      simp [oz,zero,P,s,f]
    have dd := lt_of_le_of_ne (dp u) (Ne.symm zero)
    have eq : d u*(2*s u-1)=2*o u-d u := by dsimp only [s]; field_simp
    by_cases heavy : 0≤2*s u-1
    · have x : 0≤2*o u-d u := eq ▸ mul_nonneg dd.le heavy
      dsimp only [P,f]
      rw [max_eq_right heavy,max_eq_right x,←eq]
      nlinarith only [mul_le_mul_of_nonneg_right (od u) (mul_nonneg cg heavy)]
    · have neg : 2*o u-d u≤0 := eq ▸ mul_nonpos_of_nonneg_of_nonpos dd.le (le_of_not_ge heavy)
      simp only [P,f,max_eq_left neg,max_eq_left (le_of_not_ge heavy),mul_zero,sub_zero,zero_mul]
      exact (mul_comm _ _).le
  have verts := sum_le_sum (s:=univ) (fun u _ => vertex u)
  simp only [sum_sub_distrib,←mul_sum] at verts
  have edges := oriented_mass G B orient
  change (∑ u, o u) = _ at edges
  change H*(∑ u, o u) - (H-L)*(∑ u, P u) ≤ _ at verts
  rw [edges] at verts
  change 2*H*G.edgeFinset.card ≤ _ + 2*(H-L)*(∑ u, P u) + _
  linear_combination 2*verts + mass + limit + 2*err

theorem cut_card_bound {n : ℕ} {J : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free J)
    (S : Finset (Fin n)) (bip : J.IsBipartiteWith (S : Set (Fin n)) (Sᶜ : Finset (Fin n))) :
    2*(J.edgeFinset.card:ℝ) ≤ (n:ℝ)^(4/3:ℝ)+4*n := by
  classical
  have rect := bipartite_rectangle hf bip
  rw [card_compl,Fintype.card_fin] at rect
  have sz : S.card≤n := by simpa only [card_univ,Fintype.card_fin] using card_le_univ S
  have prod : 4*(S.card*(n-S.card)) ≤ n^2 := by
    have eq : S.card+(n-S.card)=n := Nat.add_sub_of_le sz
    nlinarith [Nat.zero_le ((S.card)^2),sq_nonneg ((S.card:ℤ)-((n-S.card:ℕ):ℤ))]
  have sq := Nat.pow_le_pow_left prod 2
  have e : (2*(J.edgeFinset.card-2*n))^3 ≤ n^4 := by
    nlinarith only [rect,sq]
  have re : ((2*(J.edgeFinset.card-2*n):ℕ):ℝ)^3 ≤ (n:ℝ)^4 := by exact_mod_cast e
  have np : 0≤(n:ℝ) := Nat.cast_nonneg _
  have pw : ((n:ℝ)^(4/3:ℝ))^3 = (n:ℝ)^4 := by
    rw [← Real.rpow_mul_natCast np]
    norm_num
  have cube := (pow_le_pow_iff_left₀ (by positivity : 0 ≤ ((2*(J.edgeFinset.card-2*n):ℕ):ℝ))
    (Real.rpow_nonneg np _) (by decide : 3≠0)).mp (re.trans_eq pw.symm)
  by_cases h : 2*n ≤ J.edgeFinset.card
  · simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h] at cube
    push_cast at cube
    linarith only [cube]
  have hn : (J.edgeFinset.card:ℝ)≤2*n := by exact_mod_cast le_of_not_ge h
  linarith only [hn,Real.rpow_nonneg np (4/3:ℝ)]

theorem flux_bound {n : ℕ} {G : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free G)
    (B : Fin n → Fin n → Prop) [DecidableRel B] (orient : ∀ u v, G.Adj u v → (B u v ↔ ¬B v u)) :
    2*(∑ v, max 0 (2*(((G.neighborFinset v).filter (B v)).card:ℝ)-G.degree v)) ≤
      (n:ℝ)^(4/3:ℝ) + 4*n := by
  classical
  let o := fun v => (((G.neighborFinset v).filter (B v)).card:ℝ)
  let ds := fun v => 2*o v-(G.degree v:ℝ)
  let S := univ.filter (fun v => 0<ds v)
  let p := fun v => if v∈S then (1:ℝ) else 0
  let J : SimpleGraph (Fin n) := {
    Adj := fun u v => G.Adj u v ∧ ¬(u∈S ↔ v∈S)
    symm := ⟨fun u v h => ⟨h.1.symm,fun e => h.2 e.symm⟩⟩
    loopless := ⟨fun u h => h.1.ne rfl⟩ }
  letI : DecidableRel J.Adj := fun u v => Classical.propDecidable _
  have sub : J≤G := fun _ _ h => h.1
  have free : (cycleGraph 6).Free J := fun emb => hf (emb.trans ⟨Copy.ofLE J G sub⟩)
  have bip : J.IsBipartiteWith (S : Set (Fin n)) (Sᶜ : Finset (Fin n)) := by
    constructor
    · exact Set.disjoint_left.mpr (fun v hv h => (Finset.mem_compl.mp h) hv)
    intro u v h
    change G.Adj u v ∧ ¬(u∈S ↔ v∈S) at h
    simp only [Finset.mem_coe,mem_compl]
    tauto
  have cut := cut_card_bound free S bip
  let O := fun u v => if B u v then p u else 0
  let K := fun u v => if J.Adj u v then (1:ℝ) else 0
  have row (e : G.Dart) :
      2*(O e.fst e.snd+O e.snd e.fst) - (p e.fst+p e.snd) ≤ K e.fst e.snd := by
    have rot := orient _ _ e.adj
    dsimp only [O,p,K,J]
    simp only [e.adj,true_and]
    split_ifs <;> norm_num at * <;> tauto
  have sm := sum_le_sum (s:=univ) (fun e _ => row e)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at sm
  rw [←flip_sum G O,←flip_sum G (fun u _ => p u)] at sm
  have out := tail_weights G B p
  change (∑ e : G.Dart, O e.fst e.snd) = _ at out
  rw [out] at sm
  have degsum := sum_darts_by_neighbors G (fun u _ => p u)
  simp only [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree] at degsum
  rw [degsum] at sm
  have cross : (∑ e : G.Dart, K e.fst e.snd) = 2*(J.edgeFinset.card:ℝ) := by
    rw [sum_darts_by_neighbors]
    have eq (u : Fin n) : ((G.neighborFinset u).filter (J.Adj u))=J.neighborFinset u := by
      ext v
      simp only [mem_filter,mem_neighborFinset,and_iff_right_iff_imp]
      exact fun h => sub h
    have cells (u : Fin n) : (∑ v ∈ G.neighborFinset u, K u v) = (J.degree u:ℝ) := by
      dsimp only [K]
      have h := Finset.card_filter (J.Adj u) (G.neighborFinset u)
      rw [eq,card_neighborFinset_eq_degree] at h
      exact_mod_cast h.symm
    simp only [cells]
    exact_mod_cast J.sum_degrees_eq_twice_card_edges
  rw [cross] at sm
  have iden (u : Fin n) : max 0 (ds u) = 2*(o u*p u) - (G.degree u:ℝ)*p u := by
    by_cases pos : 0<ds u
    · have hs : u∈S := mem_filter.mpr ⟨mem_univ _,pos⟩
      simp [max_eq_right pos.le,ds,p,hs]
    · have hs : u∉S := fun h => pos (mem_filter.mp h).2
      simp [max_eq_left (le_of_not_gt pos),p,hs]
  change 2*(∑ u, max 0 (ds u)) ≤ _
  simp only [iden,sum_sub_distrib,←mul_sum]
  change 2*((∑ u, o u*p u)+(∑ u, o u*p u)) -
    ((∑ u, (G.degree u:ℝ)*p u)+(∑ u, (G.degree u:ℝ)*p u)) ≤ _ at sm
  exact (by convert sm using 1 <;> ring : 2*(2*∑ u, o u*p u - ∑ u, (G.degree u:ℝ)*p u) ≤ 2*(J.edgeFinset.card:ℝ)) |>.trans cut

theorem all_finite {n : ℕ} {G : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free G)
    {t : ℕ} (ht : 4≤t) :
    2*(90856/100000:ℝ)*(1-1/(t:ℝ))*G.edgeFinset.card ≤
      (1+90856/100000-7937/10000)*(n:ℝ)^(4/3:ℝ)+(8*t+4)*n := by
  classical
  obtain ⟨J,sub,light,loss⟩ := prune_triangles hf ht
  have jf : (cycleGraph 6).Free J := fun emb => hf (emb.trans ⟨Copy.ofLE J G sub⟩)
  have hsmall u v (uv : J.Adj u v) := light u v uv.symm
  obtain ⟨B,_,orient,marks⟩ := orient_books jf ht hsmall
  letI : DecidableRel B := fun u v => Classical.propDecidable _
  have bound := oriented_bound jf ht hsmall B orient marks
  dsimp only at bound
  have cut := flux_bound jf B orient
  have le : J.edgeFinset.card ≤ G.edgeFinset.card := card_le_card (edgeFinset_mono sub)
  have re : (t:ℝ)*((G.edgeFinset.card:ℝ)-J.edgeFinset.card) ≤ G.edgeFinset.card := by
    exact_mod_cast (by simpa only [Nat.cast_sub le] using loss : t*(G.edgeFinset.card-J.edgeFinset.card)≤G.edgeFinset.card)
  have tp : 0<(t:ℝ) := by exact_mod_cast (by omega : 0<t)
  have div : (1-1/(t:ℝ))*G.edgeFinset.card ≤ J.edgeFinset.card := by
    field_simp [tp.ne']
    linarith only [re]
  have p : (0:ℝ) ≤ 90856/100000-7937/10000 := by norm_num
  nlinarith only [bound,mul_le_mul_of_nonneg_left cut p,
    mul_le_mul_of_nonneg_left div (by norm_num : (0:ℝ)≤2*(90856/100000)),
    (Nat.cast_nonneg n : (0:ℝ)≤n)]


end BookOrientation

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact BookOrientation.all_finite
