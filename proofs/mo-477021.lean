import OMAStatements.S_mo_477021
open Finset Int
theorem OMA.solution:type_of% @OMA.S_mo_477021.main:=by
  intro n x hx
  let d k:=if x k=0∨x k=1 then 1 else min (x k) (1-x k)
  let s:=insert 1 (univ.image d)
  have hs:s.Nonempty:=insert_nonempty _ _
  let c:=s.min' hs/2
  have hc:0<c:=div_pos ((lt_min'_iff s hs).2 fun v hv=>by
    rcases mem_insert.1 hv with rfl|h
    · norm_num
    · rcases mem_image.1 h with ⟨k,_,rfl⟩
      have:=hx k;dsimp[d];split_ifs with e
      · norm_num
      · push Not at e;exact lt_min (lt_of_le_of_ne this.1 e.1.symm) (by linarith[lt_of_le_of_ne this.2 e.2])) (by norm_num)
  obtain ⟨M,hM⟩:=exists_nat_gt (1/c)
  have hMp:(0:ℝ)<M:=lt_trans (by positivity) hM
  refine ⟨c,hc,Set.infinite_of_forall_exists_gt fun B=>?_⟩
  let y k:=(B+1:ℕ)*x k
  let g:Fin (M^n+1)→Fin n→Fin M:=fun j k=>⟨⌊M*fract (j*y k)⌋₊,(Nat.floor_lt (by positivity)).2 (by nlinarith[fract_lt_one ((j:ℝ)*y k)])⟩
  obtain ⟨i,j,hij,heq⟩:=Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  wlog hlt:i.1<j.1 generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) (Fin.val_ne_of_ne hij.symm))
  let L:=(j.1-i.1)*(B+1)+1
  have hL:0<L:=by omega
  refine ⟨L,⟨hL,fun k l hl=>?_⟩,by have:1≤j.1-i.1:=Nat.sub_pos_of_lt hlt;dsimp[L];nlinarith⟩
  have hl':=mem_Icc.1 hl
  have hLp:(0:ℝ)<L:=by exact_mod_cast hL
  rw[sub_div' hLp.ne',abs_div,abs_of_pos hLp,div_le_div_iff_of_pos_right hLp]
  have hc1:2*c≤1:=by dsimp[c];linarith[s.min'_le 1 (by simp[s])]
  by_cases h0:x k=0
  · rw[h0];simp;linarith[show(1:ℝ)≤l by exact_mod_cast hl'.1]
  by_cases h1:x k=1
  · rw[h1,one_mul];exact le_trans (by linarith[show(l:ℝ)+1≤L by exact_mod_cast (by omega:l+1≤L)]) (le_abs_self _)
  have hck:2*c≤x k∧2*c≤1-x k:=by have:=s.min'_le (d k) (by simp[s]);dsimp[c,d] at *;simp[h0,h1] at this;exact ⟨by linarith,by linarith⟩
  have hf:⌊M*fract ((i:ℝ)*y k)⌋₊=⌊M*fract ((j:ℝ)*y k)⌋₊:=congrArg (fun f=>(f k).1) heq
  have hfl (t:ℝ):=And.intro (Nat.floor_le (show 0≤M*fract t by positivity)) (Nat.lt_floor_add_one (M*fract t))
  have ⟨hfi,hfi'⟩:=hfl (i*y k)
  have ⟨hfj,hfj'⟩:=hfl (j*y k)
  rw[hf] at hfi hfi'
  have hMc:1<M*c:=(div_lt_iff₀ hc).1 hM
  let z:ℤ:=⌊(j:ℝ)*y k⌋-⌊(i:ℝ)*y k⌋-l
  rw[show x k*L-l=x k+fract (j*y k)-fract (i*y k)+z by
    have e1:=floor_add_fract ((j:ℝ)*y k)
    have e2:=floor_add_fract ((i:ℝ)*y k)
    push_cast[z,L,y,Nat.cast_sub hlt.le] at *;nlinarith]
  rcases le_or_gt 0 z with h|h
  · exact le_trans (by nlinarith[show(0:ℝ)≤z by exact_mod_cast h]) (le_abs_self _)
  · exact le_trans (by nlinarith[show(z:ℝ)≤-1 by exact_mod_cast (by omega:z≤-1)]) (neg_le_abs _)
