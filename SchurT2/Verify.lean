/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2

/-!
# Complete Pure-Kernel Axiom Verification Audit for `SchurT2`

Prints the Lean 4 kernel axioms used by every public theorem across all nine proof modules
of `SchurT2` (`Lower`, `Direct`, `DirectWf`, `Symbolic`, `SymbolicWf`, `Results`, `SymGen`,
`Control`, and `Block`).
A clean audit must show only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) — never `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom
axiom.
-/

-- SchurT2.Lower (23 declarations)
#print axioms SchurT2.foldl_add
#print axioms SchurT2.total_nil
#print axioms SchurT2.total_cons
#print axioms SchurT2.total_ge
#print axioms SchurT2.list_succ
#print axioms SchurT2.restricts_holds
#print axioms SchurT2.colOf_eq
#print axioms SchurT2.no_single
#print axioms SchurT2.no_pair
#print axioms SchurT2.smF_lt
#print axioms SchurT2.smF_zero
#print axioms SchurT2.smF_one
#print axioms SchurT2.small_good
#print axioms SchurT2.zero_or_one
#print axioms SchurT2.five_values
#print axioms SchurT2.smallValue_holds
#print axioms SchurT2.lowF_lt
#print axioms SchurT2.lowF_zero
#print axioms SchurT2.lowF_one
#print axioms SchurT2.lowF_two
#print axioms SchurT2.lower_holds
#print axioms SchurT2.schurValue_of_none
#print axioms SchurT2.conjecture_of_none

-- SchurT2.Direct (24 declarations)
#print axioms SchurT2.sumOf_one
#print axioms SchurT2.sumOf_step
#print axioms SchurT2.sumOf_good
#print axioms SchurT2.holds_pos
#print axioms SchurT2.holds_neg
#print axioms SchurT2.holds_tail
#print axioms SchurT2.sat_of_holds
#print axioms SchurT2.mem_nrange
#print axioms SchurT2.k1_holds
#print axioms SchurT2.kr_holds
#print axioms SchurT2.col_true
#print axioms SchurT2.row_div
#print axioms SchurT2.fam_row
#print axioms SchurT2.cast_row
#print axioms SchurT2.dirR_one
#print axioms SchurT2.dirR_two
#print axioms SchurT2.dirR_three
#print axioms SchurT2.r_one_true
#print axioms SchurT2.r_two_true
#print axioms SchurT2.r_three_true
#print axioms SchurT2.dir_model
#print axioms SchurT2.model_of_good_D
#print axioms SchurT2.none_of_unsat_D
#print axioms SchurT2.value_of_unsat_D

-- SchurT2.DirectWf (7 declarations)
#print axioms SchurT2.dirCol_pos
#print axioms SchurT2.dirR_pos
#print axioms SchurT2.k1_wf
#print axioms SchurT2.kr_wf
#print axioms SchurT2.dir_wf
#print axioms SchurT2.wf_D
#print axioms SchurT2.cell_D

-- SchurT2.Symbolic (22 declarations)
#print axioms SchurT2.mem_irange
#print axioms SchurT2.mem_index
#print axioms SchurT2.memA_le
#print axioms SchurT2.memVal_range
#print axioms SchurT2.ev_spec
#print axioms SchurT2.memVal_add
#print axioms SchurT2.mem_exPairs
#print axioms SchurT2.pair_sym
#print axioms SchurT2.col_sym
#print axioms SchurT2.symR_one
#print axioms SchurT2.symR_two
#print axioms SchurT2.r_sym
#print axioms SchurT2.symP_eq
#print axioms SchurT2.p_sym
#print axioms SchurT2.sumOf_rep
#print axioms SchurT2.colv
#print axioms SchurT2.k1_sym
#print axioms SchurT2.kr_sym
#print axioms SchurT2.kp_sym
#print axioms SchurT2.encF_eq
#print axioms SchurT2.model_of_good_F
#print axioms SchurT2.none_of_unsat_F

-- SchurT2.SymbolicWf (8 declarations)
#print axioms SchurT2.symCol_pos
#print axioms SchurT2.symR_pos
#print axioms SchurT2.symP_pos
#print axioms SchurT2.symK1_wf
#print axioms SchurT2.symKR_wf
#print axioms SchurT2.symKP_wf
#print axioms SchurT2.wf_F
#print axioms SchurT2.main_holds

-- SchurT2.Results (4 declarations)
#print axioms SchurT2.main
#print axioms SchurT2.symbolic_tail
#print axioms SchurT2.restricts
#print axioms SchurT2.smallValue

-- SchurT2.SymGen (27 declarations)
#print axioms SchurT2.k1_shape
#print axioms SchurT2.kr_shape
#print axioms SchurT2.kp_shape
#print axioms SchurT2.row_mul
#print axioms SchurT2.idx_row
#print axioms SchurT2.idx_inj
#print axioms SchurT2.exN_eq
#print axioms SchurT2.idx_lt
#print axioms SchurT2.gmem_pairs
#print axioms SchurT2.hit_iff
#print axioms SchurT2.hit_unique
#print axioms SchurT2.hit_true
#print axioms SchurT2.gc_ex
#print axioms SchurT2.gc_uq
#print axioms SchurT2.gr_k2
#print axioms SchurT2.gr_k3
#print axioms SchurT2.gr_k4
#print axioms SchurT2.gp_k5
#print axioms SchurT2.gp_k6
#print axioms SchurT2.gp_k7
#print axioms SchurT2.dm
#print axioms SchurT2.col_dec
#print axioms SchurT2.r1_dec
#print axioms SchurT2.r2_dec
#print axioms SchurT2.p_dec
#print axioms SchurT2.pairs_rng
#print axioms SchurT2.sym_sat

-- SchurT2.Control (4 declarations)
#print axioms SchurT2.lv_add
#print axioms SchurT2.lv_add0
#print axioms SchurT2.lv_range
#print axioms SchurT2.control_sat

-- SchurT2.Block (16 declarations)
#print axioms SchurT2.bh_range
#print axioms SchurT2.bh_two
#print axioms SchurT2.bh_one
#print axioms SchurT2.bcol_range
#print axioms SchurT2.bcol_lt
#print axioms SchurT2.bcol_three
#print axioms SchurT2.bw_add
#print axioms SchurT2.bw_zero
#print axioms SchurT2.bw_top
#print axioms SchurT2.gmem_zero
#print axioms SchurT2.gmem_top
#print axioms SchurT2.total_le
#print axioms SchurT2.total_mem
#print axioms SchurT2.block_m
#print axioms SchurT2.block_sq
#print axioms SchurT2.block_sat
