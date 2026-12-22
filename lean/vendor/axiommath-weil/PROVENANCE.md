# AxiomMath/Weil complex points

The local Lake package `Weil` adapts three files from
[AxiomMath/Weil at `27cdb204`](https://github.com/AxiomMath/Weil/tree/27cdb2049be62ee2911429b47f54774078450e32).
The [Apache 2.0 license](LICENSE) matches the [upstream license](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/LICENSE).

| Local module | Upstream sources and local changes |
| --- | --- |
| [AnalyticTopology](KroneckerReinekeWeilTopology.lean) | The complex-point section of [Definitions](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/Weil/Definitions.lean) is included directly in [AnalyticTopology](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/Weil/Defs/AlgebraicGeometry/ComplexPoints/AnalyticTopology.lean). The module defines the points, evaluation and topology. |
| [Functoriality](KroneckerReinekeWeilMaps.lean) | [Functoriality](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/Weil/AlgebraicGeometry/ComplexPoints/Functoriality.lean) uses the local topology module. The selection ends at `homeomorphZeroLocus` for an arbitrary affine open. |

The adaptations remove project-specific attributes and imports, and use the
Mathlib revision of the continuity project. The 4.37 port uses
`continuous_subtypeVal`, `Continuous.subtypeVal` and `IsOpen.isOpenMap_subtypeVal`. The [Lake configuration](lakefile.lean)
and [source hashes](sources.sha256) describe this selection. Neither module
imports the continuity project.

The production package uses relative symbolic links from
`lean/kronecker-continuity` to the two files and the license here.
Check out the repository with symbolic links enabled. The module names
and Lake roots are preserved, and each source is stored once.
The local Lake configuration also allows a standalone build of these two files.

[KroneckerReinekeWeilProjChart](../../kronecker-continuity/KroneckerReinekeWeilProjChart.lean)
imports `KroneckerReinekeWeilMaps` for the
[supplementary analytic comparison](../../REINEKE.md). The
[source map](../../audit/reineke-principal-bundle-20261215/source-map.json)
records the experiment files and their integration hashes. The local
[sources.sha256](sources.sha256) records the two adapted modules for 4.37.
