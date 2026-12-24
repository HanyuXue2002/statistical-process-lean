import Braiding.Regular
import Braiding.Vacuum
import Braiding.PolyFlow
import Braiding.Connected
import Braiding.GoodCover
import Braiding.DescentStandard
import Braiding.Exactness
import Braiding.LadderDetection
import Braiding.LadderTest
import Braiding.PrismIdentification
import Braiding.PrismNatural
import Braiding.PrismSpatial
import Braiding.JoinOrientation
import Braiding.LadderNormalized

/-! Entry point. For the hypotheses of each statement see README.md.
The printed dependencies are checked by build.ps1. -/

#print axioms Braiding.Regular.Cocycle.elementary_hopping_algebra
#print axioms Braiding.Regular.Cocycle.square
#print axioms Braiding.Regular.Cocycle.triangles
#print axioms Braiding.Regular.Cocycle.dual_operator_algebras

#print axioms Braiding.Duality.elementary_hopping_algebra
#print axioms Braiding.Duality.dual_operator_algebras
#print axioms Braiding.Duality.IsDuality.on_expansion

#print axioms Braiding.Source.translated
#print axioms Braiding.Source.on_orbit

#print axioms GeneralSphereT.Transport.Prism.triangulatedSphereTriangleIso
#print axioms GeneralSphereT.Transport.Prism.triangulatedSphereTriangleIso_representative
#print axioms GeneralSphereT.Transport.Prism.triangulatedSphereIntegralIso

#print axioms Braiding.Vacuum.scalar
#print axioms Braiding.Vacuum.strict_iff
#print axioms Braiding.Vacuum.finite_detection

#print axioms PolyFlow.conserved_of_vertex_law
#print axioms PolyFlow.classification
#print axioms PolyFlow.rationalClassification
#print axioms PolyFlow.classification_independent
#print axioms PolyFlow.classification_symm
#print axioms PolyFlow.single_face_formula
#print axioms PolyFlow.single_edge_detection_global

#print axioms Braiding.conventionAdd
#print axioms Braiding.asT_equivalent_iff
#print axioms Braiding.Enlargement.criterion
#print axioms Braiding.AllFaces.prismEquiv
#print axioms Braiding.AllFaces.prismEquiv_mk
#print axioms Braiding.Extension.Carrier.project_boundary
#print axioms Braiding.Extension.Carrier.project_fixed

#print axioms GeneralSphereT.Transport.Prism.Naturality.physicalPrism_eq

#print axioms Braiding.Cover.criterion
#print axioms Braiding.Cover.classification
#print axioms Braiding.Cover.classification_mk
#print axioms Braiding.Cover.unique_standard
#print axioms Braiding.Cover.test_of_inTop
#print axioms Braiding.Cover.test_of_completion
#print axioms Braiding.Cover.vertex_completion_bijective
#print axioms Braiding.Cover.test_of_connected

#print axioms Braiding.Cover.fill_common
#print axioms Braiding.Cover.fill_of_good
#print axioms Braiding.Cover.fills
#print axioms Braiding.Cover.fills_full
#print axioms Braiding.Carried.comparison
#print axioms Braiding.RegionOrientation.quasi_relative
#print axioms Braiding.RegionOrientation.on_fundamental
#print axioms Braiding.RegionOrientation.sphere
#print axioms Braiding.Cover.vertex_quasi
#print axioms Braiding.Cover.flag_quasi
#print axioms Braiding.Cover.completion_sphere
#print axioms Braiding.Cover.collapse_subdivide
#print axioms Braiding.Cover.faceCompletion_leftInverse
#print axioms Braiding.Cover.faceCompletion_injective
#print axioms Braiding.Cover.fromFaces_prism
#print axioms Braiding.ReadMap.allFaces_pairing
#print axioms Braiding.ReadMap.dual_bijective_of_injective
#print axioms Braiding.ReadMap.onClasses_bijective_of_injective
#print axioms Braiding.Cover.injective_of_good
#print axioms Braiding.Cover.bijective_of_good
#print axioms Braiding.Cover.test_of_good
#print axioms Braiding.Cover.goodClassification
#print axioms Braiding.Cover.goodClassification_mk
#print axioms Braiding.Cover.good_unique_standard

#print axioms Braiding.Descent.local_law_iff
#print axioms Braiding.Descent.Chart.mem_flows
#print axioms Braiding.Descent.Chart.mem_decorations
#print axioms Braiding.Descent.Chart.classification
#print axioms Braiding.Descent.Chart.resolved
#print axioms Braiding.Descent.Chart.oriented_standard
#print axioms Braiding.Descent.Chart.timeFirstClassification_apply
#print axioms Braiding.Descent.Restriction.detect
#print axioms Braiding.Descent.Chart.detect

#print axioms Braiding.Time.alt_alt_zero
#print axioms Braiding.Time.Free.equiv
#print axioms Braiding.Time.Free.free_specification
#print axioms Braiding.Time.Free.lift_edge
#print axioms Braiding.Time.EM.based_ext
#print axioms Braiding.Time.Top.onto
#print axioms Braiding.Time.View.tables
#print axioms Braiding.Time.View.Caps.cut
#print axioms Braiding.Time.View.spatial
#print axioms Braiding.Time.Common.augmentation
#print axioms Braiding.Time.View.chart
#print axioms Braiding.Time.View.timeExact
#print axioms Braiding.Time.View.marked_detect

#print axioms Braiding.Link.supported_exact_of_links
#print axioms Braiding.Link.supported_exact_of_orientation
#print axioms Braiding.Link.SphereLinks.reduced
#print axioms Braiding.Link.reduced_of_contractible
#print axioms Braiding.Link.relative_exact_of_face
#print axioms Braiding.Link.relative_exact_ball_in_sphere
#print axioms Braiding.Link.ball_links_of_realization

#print axioms Braiding.SpaceCone.get

#print axioms Braiding.Time.Ladder.common
#print axioms Braiding.Time.Ladder.timeExact
#print axioms Braiding.Time.Ladder.endpoints
#print axioms Braiding.Time.Ladder.augment
#print axioms Braiding.Time.Ladder.space
#print axioms Braiding.Time.Ladder.solutions
#print axioms Braiding.Time.Ladder.decorations
#print axioms Braiding.Time.Ladder.sphereClassification
#print axioms Braiding.Time.Ladder.zeroClassification
#print axioms Braiding.Time.Ladder.readout
#print axioms Braiding.Time.Ladder.timePrimitive_spec
#print axioms Braiding.Time.Ladder.F_stokes
#print axioms Braiding.Time.Ladder.standardFlow_apply
#print axioms Braiding.Time.Ladder.classification_mk
#print axioms Braiding.Time.Ladder.normal_form
#print axioms Braiding.Time.Ladder.simplex_detect
#print axioms Braiding.Time.Ladder.class_zero_of_simplex
#print axioms Braiding.Time.Ladder.class_eq_of_simplex
#print axioms Braiding.Time.Ladder.relative
#print axioms Braiding.Time.Ladder.ball
#print axioms Braiding.Time.Ladder.local_detection
#print axioms Braiding.Time.Ladder.relative_detection
#print axioms Braiding.Time.Ladder.class_eq_iff_on
#print axioms Braiding.Time.Ladder.one_simplex_test
#print axioms Braiding.Time.Ladder.label_eq_of_agree

#print axioms Braiding.Time.EM.toK
#print axioms Braiding.Time.EM.toK_restrict
#print axioms Braiding.Time.EM.toK_face

#print axioms Braiding.Time.DK.normalize
#print axioms Braiding.Time.DK.commute
#print axioms Braiding.Time.DK.label_eq_iff
#print axioms Braiding.Time.DK.normalized_representative

#print axioms Braiding.Time.Ladder.represents_iff
#print axioms Braiding.Time.Ladder.normalized_classification

#print axioms Braiding.Interval.pullCochain_closed
#print axioms Braiding.Interval.integral_local
#print axioms Braiding.Interval.integral_shift
#print axioms Braiding.Interval.stokes
#print axioms Braiding.Interval.conserved
#print axioms Braiding.Interval.readout_eq
#print axioms Braiding.Interval.laws
#print axioms Braiding.Interval.integral_add
#print axioms Braiding.Interval.integral_d
#print axioms Braiding.Interval.decoration
#print axioms Braiding.Interval.class_zero_of_boundary
#print axioms Braiding.Interval.class_congr
#print axioms Braiding.Interval.cylinder
#print axioms Braiding.Interval.cylinder_mk
#print axioms Braiding.Interval.comparison
#print axioms Braiding.Interval.eq_classification_of_local
#print axioms Braiding.Interval.trivial_cylinder

#print axioms Braiding.Time.Join.eval_ofFn
#print axioms Braiding.Time.Join.eval_closed
#print axioms Braiding.Time.Join.eval_terminal
#print axioms Braiding.Time.Join.eval_vertex
#print axioms Braiding.Time.Join.field_good
#print axioms Braiding.Time.Join.field_face
#print axioms Braiding.Time.Join.field_local
#print axioms Braiding.Time.Join.field_top
#print axioms Braiding.Time.Join.Encoding.joint
#print axioms Braiding.Time.Join.Encoding.mixed
#print axioms Braiding.Time.Join.Encoding.finish_apply
#print axioms Braiding.Time.Join.finish
#print axioms Braiding.Time.Join.field_at_apex
#print axioms Braiding.Time.Join.at_apex
#print axioms Braiding.Time.Join.base

#print axioms Braiding.Time.Ladder.orientCycle_twice
#print axioms Braiding.Time.Ladder.classification_raw

#print axioms Braiding.Interval.apex_stokes
#print axioms Braiding.Interval.apex_comparison
#print axioms Braiding.Interval.apex_independent
#print axioms Braiding.Interval.apex_coordinate
#print axioms Braiding.Interval.class_of_apex
#print axioms Braiding.Interval.class_of_components
#print axioms Braiding.Interval.cylinder_class
#print axioms Braiding.Interval.cylinder_eq_classification
#print axioms Braiding.Interval.classification_integral
#print axioms Braiding.Interval.sphereIntegralIso
#print axioms Braiding.Interval.sphereIntegralIso_mk
#print axioms Braiding.Interval.cycleFlow_apply
#print axioms Braiding.Interval.integral_decoration

#print axioms Braiding.Interval.Natural.cohomologyMap_id
#print axioms Braiding.Interval.Natural.cohomologyMap_comp
#print axioms Braiding.Interval.Natural.mapK_eq_denormalized
#print axioms Braiding.Interval.Natural.mapCycle_normalized
#print axioms Braiding.Interval.Natural.map_decoration
#print axioms Braiding.Interval.Natural.flowMap_id
#print axioms Braiding.Interval.Natural.flowMap_comp
#print axioms Braiding.Interval.Natural.integral_map
#print axioms Braiding.Interval.Natural.cycleFlow_map
#print axioms Braiding.Interval.Natural.cylinder_natural
#print axioms Braiding.Interval.Natural.sphereIntegralIso_natural
#print axioms Braiding.Interval.Natural.sphereIntegralIso_symm_natural

#print axioms Braiding.Interval.Spatial.integral_pullback
#print axioms Braiding.Interval.Spatial.readout_pullback
#print axioms Braiding.Interval.Spatial.closed_surjective
#print axioms Braiding.Interval.Spatial.table_pullback
#print axioms Braiding.Interval.Spatial.decoration_pullback
#print axioms Braiding.Interval.Spatial.flowPull_id
#print axioms Braiding.Interval.Spatial.flowPull_comp
#print axioms Braiding.Interval.Spatial.cycleFlow_pullback
#print axioms Braiding.Interval.Spatial.cylinder_pullback
#print axioms Braiding.Interval.Spatial.sphereIntegralIso_pullback
#print axioms Braiding.Interval.Spatial.flowEquiv
#print axioms Braiding.Interval.Spatial.sphereIntegralIso_symm_pullback
