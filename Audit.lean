import Results

-- CoreG
#print axioms Gilbreath.Seq
#print axioms Gilbreath.gap
#print axioms Gilbreath.row
#print axioms Gilbreath.row_zero
#print axioms Gilbreath.step
#print axioms Gilbreath.add_row
#print axioms Gilbreath.Binary
#print axioms Gilbreath.Live
#print axioms Gilbreath.Eventually
#print axioms Gilbreath.Good
#print axioms Gilbreath.Active
#print axioms Gilbreath.Dyadic
#print axioms Gilbreath.tail
#print axioms Gilbreath.put

-- ParityG
#print axioms Gilbreath.gap_parity
#print axioms Gilbreath.row_pow_parity
#print axioms Gilbreath.zero_from_left
#print axioms Gilbreath.dyadic_of_inactive
#print axioms Gilbreath.even_of_dyadic
#print axioms Gilbreath.active_iff

-- Ordinary
#print axioms Gilbreath.numbers
#print axioms Gilbreath.Full
#print axioms Gilbreath.Settles
#print axioms Gilbreath.numbers_next
#print axioms Gilbreath.numbers_increasing
#print axioms Gilbreath.numbers_odd
#print axioms Gilbreath.ordinary_gaps
#print axioms Gilbreath.interior
#print axioms Gilbreath.ordinaryEdge
#print axioms Gilbreath.edge_zero
#print axioms Gilbreath.edge_one
#print axioms Gilbreath.edge_next
#print axioms Gilbreath.edge_odd
#print axioms Gilbreath.edge_pair
#print axioms Gilbreath.full_iff
#print axioms Gilbreath.good_of_settles
#print axioms Gilbreath.edge_nonincrease
#print axioms Gilbreath.settles_of_good

-- Streams
#print axioms Gilbreath.col
#print axioms Gilbreath.Runs
#print axioms Gilbreath.Small
#print axioms Gilbreath.extend
#print axioms Gilbreath.put_shift
#print axioms Gilbreath.put_runs
#print axioms Gilbreath.live_left
#print axioms Gilbreath.run_bound
#print axioms Gilbreath.put_good
#print axioms Gilbreath.extend_good
#print axioms Gilbreath.parity_lock
#print axioms Gilbreath.pull_pair
#print axioms Gilbreath.good_of_pair

-- Realize
#print axioms Gilbreath.integrate
#print axioms Gilbreath.row_integrate
#print axioms Gilbreath.realize
#print axioms Gilbreath.col_even_of_dyadic

-- Spikes
#print axioms Gilbreath.Coded
#print axioms Gilbreath.Spikes
#print axioms Gilbreath.xorPrimitive
#print axioms Gilbreath.xorPrimitive_binary
#print axioms Gilbreath.xorPrimitive_row
#print axioms Gilbreath.coded_binary
#print axioms Gilbreath.coded_prefix
#print axioms Gilbreath.spikeStream
#print axioms Gilbreath.spikeStream_two
#print axioms Gilbreath.spikeStream_spacing
#print axioms Gilbreath.spikeStream_spikes
#print axioms Gilbreath.coded_spikes

-- Freeze
#print axioms Gilbreath.mass
#print axioms Gilbreath.run_loss
#print axioms Gilbreath.frozen_bad
#print axioms Gilbreath.all_put_good
#print axioms Gilbreath.active_of_all
#print axioms Gilbreath.numbers_injective
#print axioms Gilbreath.normalize_unique

-- Cover
#print axioms Gilbreath.bits
#print axioms Gilbreath.Covers
#print axioms Gilbreath.cover_shift
#print axioms Gilbreath.cover_parity
#print axioms Gilbreath.cover_triangle
#print axioms Gilbreath.cover_descent
#print axioms Gilbreath.good_of_cover

-- Pulse
#print axioms Gilbreath.spike_runs
#print axioms Gilbreath.spike_step
#print axioms Gilbreath.Tracks
#print axioms Gilbreath.tracks_live
#print axioms Gilbreath.spike_lift

-- Testing
#print axioms Gilbreath.Robust
#print axioms Gilbreath.Passes
#print axioms Gilbreath.robust_iff
#print axioms Gilbreath.robust_lengths
#print axioms Gilbreath.robust_tests
#print axioms Gilbreath.spikes_iter
#print axioms Gilbreath.pulse_chain
#print axioms Gilbreath.isolate
#print axioms Gilbreath.optimal_tests

-- Size
#print axioms Gilbreath.branch
#print axioms Gilbreath.branch_count
#print axioms Gilbreath.branch_covers
#print axioms Gilbreath.cover_size
#print axioms Gilbreath.suite
#print axioms Gilbreath.suite_size
#print axioms Gilbreath.suite_mem
#print axioms Gilbreath.suite_covers
#print axioms Gilbreath.test_lower_bound
#print axioms Gilbreath.test_attainment

-- Collapse
#print axioms Gilbreath.Repeats
#print axioms Gilbreath.Scaled
#print axioms Gilbreath.budget
#print axioms Gilbreath.block_eq
#print axioms Gilbreath.scaled_rows
#print axioms Gilbreath.collapse_bound
#print axioms Gilbreath.scaled_parents
#print axioms Gilbreath.scaled_cone
#print axioms Gilbreath.collapse_drop
#print axioms Gilbreath.budget_ge
#print axioms Gilbreath.budget_shift
#print axioms Gilbreath.collapse_from
#print axioms Gilbreath.collapse
#print axioms Gilbreath.collapse_sharp
#print axioms Gilbreath.Period
#print axioms Gilbreath.period_mod_offset
#print axioms Gilbreath.periodic_repeats
#print axioms Gilbreath.budget_const

-- Finite
#print axioms Gilbreath.Screen
#print axioms Gilbreath.screen_shorten
#print axioms Gilbreath.screen_of_full
#print axioms Gilbreath.full_of_screen_binary
#print axioms Gilbreath.screen_zero_triangle
#print axioms Gilbreath.screen_scaled_zero
#print axioms Gilbreath.screen_drop
#print axioms Gilbreath.screen_descent
#print axioms Gilbreath.screen_binary
#print axioms Gilbreath.finite_test
#print axioms Gilbreath.periodic_test
#print axioms Gilbreath.screen_ring_zero
#print axioms Gilbreath.periodic_trim
#print axioms Gilbreath.three_test

-- Ring
#print axioms Gilbreath.ring_gap_mod
#print axioms Gilbreath.ring_extreme
#print axioms Gilbreath.ring_drop
#print axioms Gilbreath.ring_screen_drop
#print axioms Gilbreath.ring_descent
#print axioms Gilbreath.ring_binary
#print axioms Gilbreath.ring_test

-- Delay
#print axioms Gilbreath.late
#print axioms Gilbreath.point
#print axioms Gilbreath.late_period
#print axioms Gilbreath.late_bound
#print axioms Gilbreath.early_zeros
#print axioms Gilbreath.parity_match
#print axioms Gilbreath.late_mod
#print axioms Gilbreath.point_odd
#print axioms Gilbreath.late_zero
#print axioms Gilbreath.late_mid
#print axioms Gilbreath.late_last
#print axioms Gilbreath.delayed_failure
#print axioms Gilbreath.late_ordinary

-- FirstGap
#print axioms Gilbreath.Shield
#print axioms Gilbreath.binary_edge_iff
#print axioms Gilbreath.ternary_row
#print axioms Gilbreath.physical_gaps
#print axioms Gilbreath.first_exception

-- Extremal
#print axioms Gilbreath.LastCase
#print axioms Gilbreath.extreme_wall
#print axioms Gilbreath.extreme_input
#print axioms Gilbreath.divisor_two_power
#print axioms Gilbreath.extreme_period
#print axioms Gilbreath.last_iff

-- Results
#print axioms Gilbreath.Through
#print axioms Gilbreath.screen_iff
#print axioms Gilbreath.recurrence_test
#print axioms Gilbreath.recurrence_local
#print axioms Gilbreath.period_screen
#print axioms Gilbreath.sharp_screen
#print axioms Gilbreath.equality_cases
#print axioms Gilbreath.outside_powers
#print axioms Gilbreath.minimal_depth
#print axioms Gilbreath.binary_robust
#print axioms Gilbreath.recurrent_robust
#print axioms Gilbreath.late_least_period
