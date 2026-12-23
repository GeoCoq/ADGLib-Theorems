#!/bin/sh
# Compile the Rocq files of ADGlib, in order (all of them without arguments).
# This is for the scripts of larus_geo/ and bench/; to build the library, use dune.
# GeoCoq must be installed (package coq-geocoq-main), or GEOCOQ must be the
# folder of its compiled theories (e.g. <GeoCoq>/_build/default/theories).
cd "$(dirname "$0")/.." || exit 1
FLAGS="${GEOCOQ:+-Q $GEOCOQ GeoCoq} -R adglib ADGlib"
FILES="$*"
if [ -z "$FILES" ]; then
  FILES="ADGlib_signature ADGlib_neutral ADGlib_neutral_2D ADGlib_euclidean ADGlib_euclidean_2D
         ADGlib_unused_neutral ADGlib_unused_neutral_2D ADGlib_unused_euclidean ADGlib_unused_euclidean_2D
         ADGlib_constant_symbols ADGlib_euclidean_constants ADGlib_euclidean_2D_constants
         ADGlib_unused_euclidean_constants ADGlib_unused_euclidean_2D_constants
         ADGlib_field ADGlib_model ADGlib_point_model ADGlib_equality_GeoCoq ADGlib_bridges ADGlib_algebra
         ADGlib_tactics ADGlib_point_tactics ADGlib_lemmas ADGlib_GM_lemmas ADGlib_area_lemmas ADGlib_constants_lemmas
         ADGlib_plane_core_GeoCoq ADGlib_plane_definitions_GeoCoq ADGlib_plane_unused_GeoCoq
         ADGlib_neutral_GeoCoq ADGlib_neutral_2D_GeoCoq ADGlib_euclidean_GeoCoq ADGlib_euclidean_2D_GeoCoq
         ADGlib_unused_neutral_GeoCoq ADGlib_unused_neutral_2D_GeoCoq
         ADGlib_unused_euclidean_GeoCoq ADGlib_unused_euclidean_2D_GeoCoq
         ADGlib_euclidean_constants_GeoCoq ADGlib_euclidean_2D_constants_GeoCoq
         ADGlib_unused_euclidean_constants_GeoCoq ADGlib_unused_euclidean_2D_constants_GeoCoq
         ADGlib_instances ADGlib_degrees ADGlib_degrees_model ADGlib_golden ADGlib_angle_degrees
         ADGlib_line_angle_degrees ADGlib_degree_unit_model
         ADGlib_rulers ADGlib_rulers_model ADGlib_signed_model ADGlib_concl_anglesum ADGlib_concl_ratio2 ADGlib_concl_sr3"
fi
for f in $FILES; do
  echo "rocq compile adglib/$f.v"
  rocq compile $FLAGS "adglib/$f.v" || exit 1
done
