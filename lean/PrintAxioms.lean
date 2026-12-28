-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws

/-!
Type checks and axiom printouts of all compared statements. Each depends only on the three
standard axioms of Lean, `propext`, `Classical.choice` and `Quot.sound`.
-/

#check @DynamoLaws.Paper.theorem_1_identity
#print axioms DynamoLaws.Paper.theorem_1_identity
#check @DynamoLaws.Paper.theorem_1_eigenvalues_pos
#print axioms DynamoLaws.Paper.theorem_1_eigenvalues_pos
#check @DynamoLaws.Paper.solution_free_decay
#print axioms DynamoLaws.Paper.solution_free_decay
#check @DynamoLaws.Paper.theorem_1_a_linf
#print axioms DynamoLaws.Paper.theorem_1_a_linf
#check @DynamoLaws.Paper.theorem_1_a_l3
#print axioms DynamoLaws.Paper.theorem_1_a_l3
#check @DynamoLaws.Paper.theorem_1_a_ball
#print axioms DynamoLaws.Paper.theorem_1_a_ball
#check @DynamoLaws.Paper.theorem_1_a_enclosure
#print axioms DynamoLaws.Paper.theorem_1_a_enclosure
#check @DynamoLaws.Paper.theorem_1_a_decay_ball
#print axioms DynamoLaws.Paper.theorem_1_a_decay_ball
#check @DynamoLaws.Paper.theorem_1_a_dipole_floor
#print axioms DynamoLaws.Paper.theorem_1_a_dipole_floor
#check @DynamoLaws.Paper.theorem_1_a_asymmetry
#print axioms DynamoLaws.Paper.theorem_1_a_asymmetry
#check @DynamoLaws.Paper.theorem_1_a_mode_floor
#print axioms DynamoLaws.Paper.theorem_1_a_mode_floor
#check @DynamoLaws.Paper.theorem_1_a_multipole_floor
#print axioms DynamoLaws.Paper.theorem_1_a_multipole_floor
#check @DynamoLaws.Paper.theorem_1_a_pure_dipole
#print axioms DynamoLaws.Paper.theorem_1_a_pure_dipole
#check @DynamoLaws.Paper.theorem_1_a_dipole_sharp
#print axioms DynamoLaws.Paper.theorem_1_a_dipole_sharp
#check @DynamoLaws.Paper.theorem_1_b_energy
#print axioms DynamoLaws.Paper.theorem_1_b_energy
#check @DynamoLaws.Paper.theorem_1_b_bounded
#print axioms DynamoLaws.Paper.theorem_1_b_bounded
#check @DynamoLaws.Paper.theorem_1_b_product
#print axioms DynamoLaws.Paper.theorem_1_b_product
#check @DynamoLaws.Paper.theorem_1_b_noSlip_constant
#print axioms DynamoLaws.Paper.theorem_1_b_noSlip_constant
#check @DynamoLaws.Paper.theorem_1_b_ball
#print axioms DynamoLaws.Paper.theorem_1_b_ball
#check @DynamoLaws.Paper.theorem_1_b_steady_power
#print axioms DynamoLaws.Paper.theorem_1_b_steady_power
#check @DynamoLaws.Paper.theorem_2_admissible
#print axioms DynamoLaws.Paper.theorem_2_admissible
#check @DynamoLaws.Paper.theorem_2_a
#print axioms DynamoLaws.Paper.theorem_2_a
#check @DynamoLaws.Paper.theorem_2_b
#print axioms DynamoLaws.Paper.theorem_2_b
#check @DynamoLaws.Paper.theorem_2_c_zonal
#print axioms DynamoLaws.Paper.theorem_2_c_zonal
#check @DynamoLaws.Paper.theorem_2_c_coupling_sign
#print axioms DynamoLaws.Paper.theorem_2_c_coupling_sign
#check @DynamoLaws.Paper.theorem_2_c_coupling_values
#print axioms DynamoLaws.Paper.theorem_2_c_coupling_values
#check @DynamoLaws.Paper.theorem_2_c_triaxial
#print axioms DynamoLaws.Paper.theorem_2_c_triaxial
#check @DynamoLaws.Paper.theorem_2_c_spheroid
#print axioms DynamoLaws.Paper.theorem_2_c_spheroid
#check @DynamoLaws.Paper.theorem_2_d
#print axioms DynamoLaws.Paper.theorem_2_d
#check @DynamoLaws.Paper.theorem_2_d_quadrature
#print axioms DynamoLaws.Paper.theorem_2_d_quadrature
#check @DynamoLaws.Paper.theorem_2_d_spheroid
#print axioms DynamoLaws.Paper.theorem_2_d_spheroid
#check @DynamoLaws.Paper.theorem_3_eigenvalue
#print axioms DynamoLaws.Paper.theorem_3_eigenvalue
#check @DynamoLaws.Paper.theorem_3_a_identity
#print axioms DynamoLaws.Paper.theorem_3_a_identity
#check @DynamoLaws.Paper.theorem_3_a_decay
#print axioms DynamoLaws.Paper.theorem_3_a_decay
#check @DynamoLaws.Paper.theorem_3_a_partition
#print axioms DynamoLaws.Paper.theorem_3_a_partition
#check @DynamoLaws.Paper.theorem_3_a_factored
#print axioms DynamoLaws.Paper.theorem_3_a_factored
#check @DynamoLaws.Paper.theorem_3_a_ratio
#print axioms DynamoLaws.Paper.theorem_3_a_ratio
#check @DynamoLaws.Paper.theorem_3_b_identity
#print axioms DynamoLaws.Paper.theorem_3_b_identity
#check @DynamoLaws.Paper.theorem_3_b_no_poloidal
#print axioms DynamoLaws.Paper.theorem_3_b_no_poloidal
#check @DynamoLaws.Paper.theorem_3_b_ceiling
#print axioms DynamoLaws.Paper.theorem_3_b_ceiling
#check @DynamoLaws.Paper.theorem_3_b_factored
#print axioms DynamoLaws.Paper.theorem_3_b_factored
#check @DynamoLaws.Paper.theorem_4_a
#print axioms DynamoLaws.Paper.theorem_4_a
#check @DynamoLaws.Paper.theorem_4_a_threshold
#print axioms DynamoLaws.Paper.theorem_4_a_threshold
#check @DynamoLaws.Paper.theorem_4_a_ball
#print axioms DynamoLaws.Paper.theorem_4_a_ball
#check @DynamoLaws.Paper.theorem_4_b
#print axioms DynamoLaws.Paper.theorem_4_b
#check @DynamoLaws.Paper.theorem_4_b_noSlip
#print axioms DynamoLaws.Paper.theorem_4_b_noSlip
#check @DynamoLaws.Paper.theorem_4_b_ball
#print axioms DynamoLaws.Paper.theorem_4_b_ball
#check @DynamoLaws.Paper.theorem_4_b_total_power
#print axioms DynamoLaws.Paper.theorem_4_b_total_power
#check @DynamoLaws.Paper.theorem_5_a
#print axioms DynamoLaws.Paper.theorem_5_a
#check @DynamoLaws.Paper.theorem_5_b
#print axioms DynamoLaws.Paper.theorem_5_b
#check @DynamoLaws.Paper.theorem_5_b_sharp
#print axioms DynamoLaws.Paper.theorem_5_b_sharp
